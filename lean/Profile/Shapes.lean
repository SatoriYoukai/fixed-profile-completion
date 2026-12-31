import Profile.Blocks

/-!
# A proof-carrying tree representation

A fork has exactly one child per block. The labels are computed by
prepending blocks. Neither the internal words nor the codewords need
to be trusted data. In particular distinctness of all labels is proved
for every shape using the unique block parse.
-/

namespace Profile

open Schutzenberger

inductive Shape (k : Nat) where
  | tip
  | fork (child : Fin k → Shape k)

abbrev Node := W × Bool

def nodes (B : List W) (s : W) : Shape B.length → List Node
  | .tip => [(s,false)]
  | .fork child =>
    (s,true) :: (List.finRange B.length).flatMap fun j =>
      nodes B (B.get j ++ s) (child j)

variable {B P : List W}

/-- Every label of a subtree extends its root on the left by a sequence
of blocks. -/
private theorem path_to {s : W} {shape : Shape B.length} {v : Node}
    (hv : v ∈ nodes B s shape) :
    ∃ zs : List W, Parses (listed B) zs ∧ zs.flatten ++ s = v.1 := by
  induction shape generalizing s with
  | tip =>
    rw [nodes,List.mem_singleton] at hv
    exact ⟨[],by simp [Parses],by rw [hv]; rfl⟩
  | fork f ih =>
    rw [nodes, List.mem_cons] at hv
    rcases hv with he | hv
    · exact ⟨[],by simp [Parses],by rw [he]; rfl⟩
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
      obtain ⟨zs,hz,he⟩ := ih j hj
      refine ⟨zs ++ [B.get j],parses_append.mpr ⟨hz,?_⟩,?_⟩
      · simpa only [Parses, List.mem_singleton, forall_eq, listed] using List.get_mem B j
      · simpa [List.append_assoc] using he

private theorem label_longer (h : Blocks B P) {s : W} {z : W} (hz : z ∈ B)
    {shape : Shape B.length} {v : Node} (hv : v ∈ nodes B (z ++ s) shape) :
    s.length < v.1.length := by
  obtain ⟨zs,_,he⟩ := path_to hv
  have hne : z ≠ [] := fun e => h.proper (e ▸ hz)
  have hn := List.length_pos_iff.mpr hne
  rw [← he,List.length_append,List.length_append]
  omega

private theorem sibling (h : Blocks B P) {s : W} {i j : Fin B.length}
    {a b : Shape B.length} {u v : Node}
    (hu : u ∈ nodes B (B.get i ++ s) a) (hv : v ∈ nodes B (B.get j ++ s) b)
    (eq : u.1 = v.1) : i = j := by
  obtain ⟨xs,hx,hx'⟩ := path_to hu
  obtain ⟨ys,hy,hy'⟩ := path_to hv
  have hl : (xs ++ [B.get i]).flatten ++ [] = (ys ++ [B.get j]).flatten ++ [] := by
    have e := hx'.trans (eq.trans hy'.symm)
    rw [← List.append_assoc, ← List.append_assoc] at e
    simpa using List.append_cancel_right e
  have add {zs : List W} (hz : Parses (listed B) zs) (k : Fin B.length) :
      Parses (listed B) (zs ++ [B.get k]) := by
    exact parses_append.mpr ⟨hz,by simp [Parses,listed]⟩
  have hs := (h.uniq (add hx i) (add hy j) h.root h.root hl).1
  have hlast : B.get i = B.get j := by
    have r := congrArg List.reverse hs
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at r
    exact (List.cons.inj r).1
  exact Fin.ext ((List.getElem_inj h.nodup).mp hlast)

private theorem labels_distinct (h : Blocks B P) (s : W) (shape : Shape B.length) :
    (nodes B s shape).Pairwise (fun u v => u.1 ≠ v.1) := by
  induction shape generalizing s with
  | tip => simp [nodes]
  | fork f ih =>
    rw [nodes, List.pairwise_cons, List.pairwise_flatMap]
    refine ⟨?_,fun j _ => ih j _,?_⟩
    · intro v hv he
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
      have hl := label_longer h (List.get_mem B j) hj
      exact Nat.ne_of_lt hl (congrArg List.length he)
    · refine List.Pairwise.imp (fun {i j} hne u hu v hv he => ?_) (List.nodup_finRange _)
      exact hne (sibling h hu hv he)

private theorem has_root (B : List W) (s : W) (t : Shape B.length) :
    ∃ c : Bool, (s,c) ∈ nodes B s t := by
  cases t with
  | tip => exact ⟨false,by simp [nodes]⟩
  | fork f => exact ⟨true,by simp [nodes]⟩

private theorem has_children {s w : W} {t : Shape B.length} (hw : (w,true) ∈ nodes B s t)
    {z : W} (hz : z ∈ B) : ∃ c : Bool, (z ++ w,c) ∈ nodes B s t := by
  induction t generalizing s with
  | tip => simp [nodes] at hw
  | fork f ih =>
    rw [nodes, List.mem_cons] at hw
    rcases hw with h | hw
    · obtain rfl := (Prod.mk.inj h).1
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
      obtain ⟨c,hc⟩ := has_root B (B.get j ++ w) (f j)
      rw [nodes]
      exact ⟨c,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hc⟩)⟩
    · obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hw
      obtain ⟨c,hc⟩ := ih j hv
      rw [nodes]
      exact ⟨c,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj,hc⟩)⟩

private theorem has_parent {s w : W} {c : Bool} {t : Shape B.length}
    (hw : (w,c) ∈ nodes B s t) (hne : w ≠ s) :
    ∃ z ∈ B, ∃ u : W, (u,true) ∈ nodes B s t ∧ z ++ u = w := by
  induction t generalizing s with
  | tip =>
    rw [nodes,List.mem_singleton] at hw
    exact False.elim (hne (Prod.mk.inj hw).1)
  | fork f ih =>
    rw [nodes,List.mem_cons] at hw
    rcases hw with h | hw
    · exact False.elim (hne (Prod.mk.inj h).1)
    obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hw
    rw [nodes]
    by_cases h : w = B.get j ++ s
    · exact ⟨_,List.get_mem _ j,s,List.mem_cons_self,h.symm⟩
    obtain ⟨z,hz,u,hu,he⟩ := ih j hv h
    exact ⟨z,hz,u,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj,hu⟩),he⟩

private theorem unique_color {ns : List Node} {w : W} {c d : Bool}
    (h : ns.Pairwise (fun u v => u.1 ≠ v.1))
    (hc : (w,c) ∈ ns) (hd : (w,d) ∈ ns) : c = d := by
  have hm : (ns.map Prod.fst).Nodup := List.pairwise_map.mpr h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp hd
  have e : i = j := by
    apply (List.getElem_inj (i := i) (j := j) (h₀ := by simpa) (h₁ := by simpa) hm).mp
    rw [List.getElem_map,List.getElem_map,he,hf]
  subst j
  exact (Prod.mk.inj (he.symm.trans hf)).2

def labels (ns : List Node) (c : Bool) : List W :=
  (ns.filter fun v => v.2 == c).map Prod.fst

private theorem mem_labels {ns : List Node} {w : W} {c : Bool} :
    w ∈ labels ns c ↔ (w,c) ∈ ns := by
  simp only [labels,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨u,d⟩,⟨hm,hc⟩,hw⟩
    change u = w at hw
    change d = c at hc
    subst u d
    exact hm
  · exact fun h => ⟨(w,c),⟨h,rfl⟩,rfl⟩

theorem labels_nodup (h : Blocks B P) (s : W) (t : Shape B.length) (c : Bool) :
    (labels (nodes B s t) c).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.filter _ (labels_distinct h s t))

def crown (B : List W) (f : Fin B.length → Shape B.length) := nodes B [] (.fork f)

theorem tree_of_shape (h : Blocks B P) (f : Fin B.length → Shape B.length) :
    Tree B (labels (crown B f) true) (labels (crown B f) false) := by
  have root : ([],true) ∈ crown B f := by simp [crown,nodes]
  have nodup := labels_distinct h [] (.fork f)
  refine ⟨mem_labels.mpr root,?_,?_,?_,?_⟩
  · intro he
    exact Bool.false_ne_true (unique_color nodup (mem_labels.mp he) root)
  · intro d hd hi
    exact Bool.false_ne_true (unique_color nodup (mem_labels.mp hd) (mem_labels.mp hi))
  · intro z hz s hs
    obtain ⟨c,hc⟩ := has_children (B := B) (s := []) (t := .fork f) (mem_labels.mp hs) hz
    cases c with
    | false => exact Or.inr (mem_labels.mpr hc)
    | true => exact Or.inl (mem_labels.mpr hc)
  · intro w hw he
    have someColor : ∃ c, (w,c) ∈ crown B f := by
      rcases List.mem_append.mp hw with hm | hm
      · exact ⟨true,mem_labels.mp hm⟩
      · exact ⟨false,mem_labels.mp hm⟩
    obtain ⟨c,hc⟩ := someColor
    obtain ⟨z,hz,u,hu,he⟩ := has_parent (B := B) (s := []) (t := .fork f) hc he
    exact ⟨z,hz,u,mem_labels.mpr hu,he⟩

end Profile
