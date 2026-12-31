import Profile.Decomposition

/-!
# Maximality by insertion

If every binary word can be covered as s · x · p with x in D* and
fixed finite sets of end pieces, a code extension cannot add a word u.
Otherwise cut any n-letter word in any one of n+1 places. Decompose
the two parts and insert u between their D-parses. Save the four end
pieces, appending them also as padding to give a word of length n+|u|.
Unique decipherability in the extension recovers both parses, hence
the word and the cut. Counting the outputs contradicts this injection.
-/

namespace Profile

open Schutzenberger

variable {D E P S : Lang} {u : W}

private theorem separate {xs ys xs' ys' : List W}
    (hx : u ∉ xs) (hy : u ∉ xs') (he : xs ++ u :: ys = xs' ++ u :: ys') :
    xs = xs' ∧ ys = ys' := by
  induction xs generalizing xs' with
  | nil =>
    cases xs' with
    | nil => exact ⟨rfl,(List.cons.inj he).2⟩
    | cons x xs' => exact False.elim (hy (List.mem_cons.mpr (.inl (List.cons.inj he).1)))
  | cons x xs ih =>
    cases xs' with
    | nil => exact False.elim (hx (List.mem_cons.mpr (.inl (List.cons.inj he).1.symm)))
    | cons x' xs' =>
      obtain ⟨rfl,h⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := ih (fun hm => hx (List.mem_cons_of_mem _ hm))
        (fun hm => hy (List.mem_cons_of_mem _ hm)) h
      exact ⟨rfl,rfl⟩

private abbrev Output := W × W × W × W × W

private def inserts (D : Lang) (u : W) (input : Nat × W) (out : Output) : Prop :=
  let (s,p,t,q,z) := out
  ∃ xs ys : List W, Parses D xs ∧ Parses D ys ∧
    input = ((s ++ xs.flatten ++ p).length, (s ++ xs.flatten ++ p) ++ (t ++ ys.flatten ++ q)) ∧
    z = (xs ++ u :: ys).flatten ++ (s ++ p ++ t ++ q)

private theorem inject_inserts (ec : IsCode E) (inc : ∀ w, D w → E w)
    (hu : E u) (nu : ¬ D u) (i j : Nat × W) (o : Output) :
    inserts D u i o → inserts D u j o → i = j := by
  have parse {xs ys : List W} (hx : Parses D xs) (hy : Parses D ys) :
      Parses E (xs ++ u :: ys) := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact inc _ (hx c h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact hu
      · exact inc _ (hy c h)
  obtain ⟨s,p,t,q,z⟩ := o
  rintro ⟨xs,ys,hx,hy,rfl,rfl⟩ ⟨xs',ys',hx',hy',rfl,he⟩
  have h := ec.2 _ _ (parse hx hy) (parse hx' hy') (List.append_cancel_right he)
  obtain ⟨rfl,rfl⟩ := separate (fun hm => nu (hx _ hm)) (fun hm => nu (hx' _ hm)) h
  rfl

private theorem total_inserts (f : Factorizes D P S) (n : Nat) (u : W)
    {ss ps : List W} (hs : ∀ w, S w ↔ w ∈ ss) (hp : ∀ w, P w ↔ w ∈ ps) :
    ∀ x ∈ cart (List.range (n+1)) (binary n),
      ∃ y ∈ cart ss (cart ps (cart ss (cart ps (binary (u.length+n))))), inserts D u x y := by
  rintro ⟨i,w⟩ hw
  obtain ⟨hi,hl⟩ := mem_cart.mp hw
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have hl' := (mem_binary _ _).mp hl
  obtain ⟨s,_,p,⟨hs',⟨xs,hx,rfl⟩,hp',e⟩,_⟩ := f (w.take i)
  obtain ⟨t,_,q,⟨ht,⟨ys,hy,rfl⟩,hq,e'⟩,_⟩ := f (w.drop i)
  refine ⟨(s,p,t,q,(xs ++ u :: ys).flatten ++ (s ++ p ++ t ++ q)), ?_, xs,ys,hx,hy,?_,rfl⟩
  · simp only [mem_cart, mem_binary]
    refine ⟨(hs _).mp hs',(hp _).mp hp',(hs _).mp ht,(hp _).mp hq,?_⟩
    have hlen := congrArg List.length (show
      (s ++ xs.flatten ++ p) ++ (t ++ ys.flatten ++ q) = w by
        rw [e,e',List.take_append_drop])
    simp only [List.flatten_append, List.flatten_cons, List.length_append] at hlen ⊢
    omega
  · rw [e,e',List.length_take,hl',Nat.min_eq_left hi',List.take_append_drop]

theorem maximal_of_finite_factors (fd : FiniteLanguage D)
    (fp : FiniteLanguage P) (fs : FiniteLanguage S) (f : Factorizes D P S) :
    IsMaximal D := by
  obtain ⟨ds,hd⟩ := fd
  obtain ⟨ps,hp⟩ := fp
  obtain ⟨ss,hs⟩ := fs
  intro E ec inc u hu
  by_cases hm : u ∈ ds
  · exact (hd u).mpr hm
  have nu : ¬ D u := fun h => hm ((hd _).mp h)
  let n := ss.length * (ps.length * (ss.length * (ps.length * 2 ^ u.length)))
  have h := length_le_rel (nodup_cart range_nodup (nodup_binary n))
    (inserts D u) (total_inserts f n u hs hp) (inject_inserts ec inc hu nu)
  simp only [length_cart, List.length_range, length_binary, Nat.pow_add,
    ← Nat.mul_assoc] at h
  have h' : (n+1) * 2 ^ n ≤ n * 2 ^ n := by
    simpa only [n, Nat.mul_assoc] using h
  exact False.elim (Nat.not_lt_of_ge h'
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by decide))))

end Profile
