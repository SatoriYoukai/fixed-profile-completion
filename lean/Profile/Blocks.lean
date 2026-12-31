import Profile.Maximal

/-!
# Full suffix trees over a complete prefix code

First parse binary letters from the left as blocks and a final remainder.
Then read those blocks from the right. At a leaf, emit a codeword and
return to the root. Every legal triple, with an actual codeword parse,
is reproduced by these two scans.
-/

namespace Profile

open Schutzenberger

def listed (l : List W) : Lang := fun w => w ∈ l

theorem finite_listed (l : List W) : FiniteLanguage (listed l) := ⟨l, fun _ => Iff.rfl⟩

theorem parses_append {L : Lang} {xs ys : List W} :
    Parses L (xs ++ ys) ↔ Parses L xs ∧ Parses L ys := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (List.mem_append.mpr (.inl hw)),
      fun w hw => h w (List.mem_append.mpr (.inr hw))⟩
  · rintro ⟨hx,hy⟩ w hw
    exact (List.mem_append.mp hw).elim (hx w) (hy w)

structure Blocks (B P : List W) : Prop where
  root : [] ∈ P
  proper : [] ∉ B
  nodup : B.Nodup
  free : ∀ z ∈ B, ∀ y ∈ B, z <+: y → z = y
  residual : ∀ z ∈ B, ∀ p ∈ P, ¬ z <+: p
  step : ∀ p ∈ P, ∀ c : Bool, p ++ [c] ∈ P ∨ p ++ [c] ∈ B

variable {B P I D : List W}

theorem Blocks.cover (h : Blocks B P) (w : W) :
    ∃ zs : List W, ∃ p ∈ P, Parses (listed B) zs ∧ zs.flatten ++ p = w := by
  suffices ∀ v : W, ∃ zs : List W, ∃ p ∈ P,
      Parses (listed B) zs ∧ zs.flatten ++ p = v.reverse by
    simpa only [List.reverse_reverse] using this w.reverse
  intro v
  induction v with
  | nil => exact ⟨[],[],h.root,by simp [Parses],rfl⟩
  | cons c v ih =>
    obtain ⟨zs,p,hp,hz,he⟩ := ih
    rw [List.reverse_cons, ← he, List.append_assoc]
    rcases h.step p hp c with ht | ht
    · exact ⟨zs,_,ht,hz,rfl⟩
    · refine ⟨zs ++ [p ++ [c]],[],h.root,parses_append.mpr ⟨hz,?_⟩,by simp⟩
      simpa [Parses, listed] using ht

theorem Blocks.uniq (h : Blocks B P) {zs ys : List W} {p q : W}
    (hz : Parses (listed B) zs) (hy : Parses (listed B) ys) (hp : p ∈ P) (hq : q ∈ P)
    (he : zs.flatten ++ p = ys.flatten ++ q) : zs = ys ∧ p = q := by
  induction zs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,he⟩
    | cons y ys =>
      exact False.elim (h.residual _ (parses_cons.mp hy).1 _ hp
        ⟨ys.flatten ++ q, by simpa [List.append_assoc] using he.symm⟩)
  | cons z zs ih =>
    obtain ⟨hz,hzs⟩ := parses_cons.mp hz
    cases ys with
    | nil =>
      exact False.elim (h.residual _ hz _ hq
        ⟨zs.flatten ++ p, by simpa [List.append_assoc] using he⟩)
    | cons y ys =>
      obtain ⟨hy,hys⟩ := parses_cons.mp hy
      simp only [List.flatten_cons, List.append_assoc] at he
      have hzy : z = y := by
        rcases List.append_eq_append_iff.mp he with ⟨m,hm,_⟩ | ⟨m,hm,_⟩
        · exact h.free _ hz _ hy ⟨m,hm.symm⟩
        · exact (h.free _ hy _ hz ⟨m,hm.symm⟩).symm
      subst y
      obtain ⟨rfl,rfl⟩ := ih hzs hys (List.append_cancel_left he)
      exact ⟨rfl,rfl⟩

/-- Internal vertices I and leaves D of a full tree with children z ++ s. -/
structure Tree (B I D : List W) : Prop where
  root : [] ∈ I
  proper : [] ∉ D
  disjoint : ∀ d ∈ D, d ∉ I
  branch : ∀ z ∈ B, ∀ s ∈ I, z ++ s ∈ I ∨ z ++ s ∈ D
  parent : ∀ w ∈ I ++ D, w ≠ [] → ∃ z ∈ B, ∃ s ∈ I, z ++ s = w

private def advance (I : List W) (z : W) (out : W × List W) : W × List W :=
  let x := z ++ out.1
  if x ∈ I then (x,out.2) else ([],x :: out.2)

private def scan (I : List W) (zs : List W) (cs : List W := []) : W × List W :=
  zs.foldr (advance I) ([],cs)

private theorem scan_append (I : List W) (zs ys cs ds : List W)
    (he : scan I ys cs = ([],ds)) : scan I (zs ++ ys) cs = scan I zs ds := by
  unfold scan at *
  rw [List.foldr_append, he]

private theorem scan_sound (t : Tree B I D) {zs : List W}
    (hz : Parses (listed B) zs) :
    (scan I zs).1 ∈ I ∧ Parses (listed D) (scan I zs).2 ∧
    (scan I zs).1 ++ (scan I zs).2.flatten = zs.flatten := by
  induction zs with
  | nil => exact ⟨t.root,by simp [scan, Parses],rfl⟩
  | cons z zs ih =>
    obtain ⟨hz,hzs⟩ := parses_cons.mp hz
    obtain ⟨hs,hcs,he⟩ := ih hzs
    change (advance I z (scan I zs)).1 ∈ I ∧ Parses (listed D) (advance I z (scan I zs)).2 ∧
      (advance I z (scan I zs)).1 ++ (advance I z (scan I zs)).2.flatten = (z :: zs).flatten
    unfold advance
    have hb := t.branch _ hz _ hs
    dsimp only
    split
    · rename_i h
      exact ⟨h,hcs,by simp only [List.flatten_cons, List.append_assoc, he]⟩
    · rename_i h
      refine ⟨t.root,parses_cons.mpr ⟨hb.resolve_left h,hcs⟩,?_⟩
      simp only [List.flatten_cons, List.nil_append, List.append_assoc, he]

private theorem internal_path (h : Blocks B P) (t : Tree B I D) {s : W} (hs : s ∈ I) :
    ∃ zs : List W, Parses (listed B) zs ∧ zs.flatten = s ∧
      ∀ cs : List W, scan I zs cs = (s,cs) := by
  induction n : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    subst n
    by_cases he : s = []
    · subst s
      exact ⟨[],by simp [Parses],rfl,fun _ => rfl⟩
    obtain ⟨z,hz,y,hy,rfl⟩ := t.parent _ (List.mem_append.mpr (.inl hs)) he
    have hne : z ≠ [] := fun e => h.proper (e ▸ hz)
    have hlt : y.length < (z ++ y).length := by
      have := List.length_pos_iff.mpr hne
      rw [List.length_append]
      omega
    obtain ⟨zs,hzs,he,hr⟩ := ih _ hlt hy rfl
    refine ⟨z :: zs,parses_cons.mpr ⟨hz,hzs⟩,by rw [List.flatten_cons,he],fun cs => ?_⟩
    change advance I z (scan I zs cs) = _
    rw [hr]
    simp [advance,hs]

private theorem leaf_path (h : Blocks B P) (t : Tree B I D) {d : W} (hd : d ∈ D) :
    ∃ zs : List W, Parses (listed B) zs ∧ zs.flatten = d ∧
      ∀ cs : List W, scan I zs cs = ([],d :: cs) := by
  have hne : d ≠ [] := fun e => t.proper (e ▸ hd)
  obtain ⟨z,hz,y,hy,rfl⟩ := t.parent _ (List.mem_append.mpr (.inr hd)) hne
  obtain ⟨zs,hzs,he,hr⟩ := internal_path h t hy
  refine ⟨z :: zs,parses_cons.mpr ⟨hz,hzs⟩,by rw [List.flatten_cons,he],fun cs => ?_⟩
  change advance I z (scan I zs cs) = _
  rw [hr]
  simp [advance,t.disjoint _ hd]

private theorem scan_complete (h : Blocks B P) (t : Tree B I D)
    {s : W} (hs : s ∈ I) {cs : List W} (hc : Parses (listed D) cs) :
    ∃ zs : List W, Parses (listed B) zs ∧ zs.flatten = s ++ cs.flatten ∧
      scan I zs = (s,cs) := by
  have mid : ∃ ys : List W, Parses (listed B) ys ∧ ys.flatten = cs.flatten ∧
      scan I ys = ([],cs) := by
    induction cs with
    | nil => exact ⟨[],by simp [Parses],rfl,rfl⟩
    | cons d cs ih =>
      obtain ⟨hd,hcs⟩ := parses_cons.mp hc
      obtain ⟨zs,hz,he,hr⟩ := leaf_path h t hd
      obtain ⟨ys,hy,he',hr'⟩ := ih hcs
      exact ⟨zs ++ ys,parses_append.mpr ⟨hz,hy⟩,
        by rw [List.flatten_append,he,he',List.flatten_cons],
        (scan_append _ _ _ _ _ hr').trans (hr _)⟩
  obtain ⟨zs,hz,he,hr⟩ := internal_path h t hs
  obtain ⟨ys,hy,he',hr'⟩ := mid
  exact ⟨zs ++ ys,parses_append.mpr ⟨hz,hy⟩,
    by rw [List.flatten_append,he,he'],(scan_append _ _ _ _ _ hr').trans (hr _)⟩

/-- Unique decomposition with an explicit codeword parse in the middle.
This gives both unique decipherability and the required language-level
bijection. -/
structure Exact (D P I : List W) : Prop where
  roots : [] ∈ I ∧ [] ∈ P
  proper : [] ∉ D
  total : ∀ w : W, ∃ s ∈ I, ∃ cs : List W, ∃ p ∈ P,
    Parses (listed D) cs ∧ s ++ cs.flatten ++ p = w
  unique : ∀ {s t : W} {xs ys : List W} {p q : W},
    s ∈ I → t ∈ I → Parses (listed D) xs → Parses (listed D) ys → p ∈ P → q ∈ P →
    s ++ xs.flatten ++ p = t ++ ys.flatten ++ q → s = t ∧ xs = ys ∧ p = q

theorem exact_tree (h : Blocks B P) (t : Tree B I D) : Exact D P I := by
  refine ⟨⟨t.root,h.root⟩,t.proper,?_,?_⟩
  · intro w
    obtain ⟨zs,p,hp,hz,he⟩ := h.cover w
    obtain ⟨hs,hcs,hx⟩ := scan_sound t hz
    exact ⟨_,hs,_,p,hp,hcs,by rw [hx,he]⟩
  · intro s s' cs cs' p p' hs hs' hc hc' hp hp' he
    obtain ⟨zs,hz,hx,hr⟩ := scan_complete h t hs hc
    obtain ⟨zs',hz',hx',hr'⟩ := scan_complete h t hs' hc'
    rw [← hx, ← hx'] at he
    obtain ⟨rfl,rfl⟩ := h.uniq hz hz' hp hp' he
    have hss := Prod.mk.inj (hr.symm.trans hr')
    exact ⟨hss.1,hss.2,rfl⟩

theorem Exact.isCode (h : Exact D P I) : IsCode (listed D) := by
  refine ⟨h.proper,fun xs ys hx hy he => ?_⟩
  exact (h.unique h.roots.1 h.roots.1 hx hy h.roots.2 h.roots.2 (by rw [he])).2.1

theorem Exact.factorizes (h : Exact D P I) : Factorizes (listed D) (listed P) (listed I) := by
  intro w
  obtain ⟨s,hs,cs,p,hp,hc,he⟩ := h.total w
  refine ⟨s,cs.flatten,p,⟨hs,⟨cs,hc,rfl⟩,hp,he⟩,?_⟩
  rintro s' x' p' ⟨hs',⟨cs',hc',rfl⟩,hp',he'⟩
  obtain ⟨rfl,rfl,rfl⟩ := h.unique hs' hs hc' hc hp' hp (he'.trans he.symm)
  exact ⟨rfl,rfl,rfl⟩

theorem Exact.maximal (h : Exact D P I) : FiniteMaximalCode (listed D) :=
  ⟨finite_listed _,h.isCode,maximal_of_finite_factors (finite_listed _)
    (finite_listed _) (finite_listed _) h.factorizes⟩

def flipWords (ds : List W) := ds.map List.reverse

private def mirror (cs : List W) := (flipWords cs).reverse

@[simp] theorem mem_flip {w : W} {ds : List W} : w ∈ flipWords ds ↔ w.reverse ∈ ds := by
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    simpa only [List.reverse_reverse] using hx
  · exact fun hw => List.mem_map.mpr ⟨w.reverse,hw,List.reverse_reverse w⟩

private theorem mirror_inv (cs : List W) : mirror (mirror cs) = cs := by
  simp [mirror,flipWords,List.map_reverse,Function.comp_def]

private theorem mirror_parses {cs : List W} (hc : Parses (listed D) cs) :
    Parses (listed (flipWords D)) (mirror cs) := by
  intro w hw
  have hm := mem_flip.mp (List.mem_reverse.mp hw)
  exact mem_flip.mpr (hc _ hm)

private theorem mirror_back {cs : List W} (hc : Parses (listed (flipWords D)) cs) :
    Parses (listed D) (mirror cs) := by
  intro w hw
  have h := mem_flip.mp (hc _ (mem_flip.mp (List.mem_reverse.mp hw)))
  rw [List.reverse_reverse] at h
  exact h

private theorem mirror_flatten (cs : List W) : (mirror cs).flatten = cs.flatten.reverse :=
  List.reverse_flatten.symm

theorem Exact.flip (h : Exact D P I) : Exact (flipWords D) (flipWords I) (flipWords P) := by
  refine ⟨⟨mem_flip.mpr h.roots.2,mem_flip.mpr h.roots.1⟩,
    fun he => h.proper (mem_flip.mp he),?_,?_⟩
  · intro w
    obtain ⟨s,hs,cs,p,hp,hc,he⟩ := h.total w.reverse
    refine ⟨p.reverse,List.mem_map.mpr ⟨_,hp,rfl⟩,mirror cs,s.reverse,
      List.mem_map.mpr ⟨_,hs,rfl⟩,mirror_parses hc,?_⟩
    simpa only [List.reverse_append,List.reverse_reverse,mirror_flatten,List.append_assoc]
      using congrArg List.reverse he
  · intro s t xs ys p q hs ht hx hy hp hq he
    obtain ⟨h1,h2,h3⟩ := h.unique (mem_flip.mp hp) (mem_flip.mp hq)
      (mirror_back hx) (mirror_back hy) (mem_flip.mp hs) (mem_flip.mp ht)
      (by simpa only [List.reverse_append,mirror_flatten,List.append_assoc]
        using congrArg List.reverse he)
    exact ⟨by simpa using congrArg List.reverse h3,
      by simpa only [mirror_inv] using congrArg mirror h2,
      by simpa using congrArg List.reverse h1⟩

end Profile
