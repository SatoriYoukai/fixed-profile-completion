import Profile.Certificate

/-!
# Covering all pairs

Each row names a prescribed word and points to some occurrences of
that word in the leaf lists. A bit is set only after a verified lookup.
A nonzero intersection of two masks therefore supplies a common tree.
There is no search for trees in the trusted part of the proof.
-/

namespace Profile.Cover
open Schutzenberger

abbrev Link := Nat × Nat
abbrev Row := W × List Link

def hit (trees : List Sample) (w : W) (link : Link) : Bool :=
  match trees[link.1]? with
  | none => false
  | some t => t.leaves[link.2]? == some w

def mask (trees : List Sample) (w : W) : List Link → Nat
  | [] => 0
  | link :: links =>
    if hit trees w link then (2 ^ link.1) ||| mask trees w links
    else mask trees w links

def masks (trees : List Sample) (rows : List Row) :=
  rows.map fun row => mask trees row.1 row.2

def intersect (ms : List Nat) : Bool :=
  ms.all fun x => ms.all fun y => x &&& y != 0

private theorem mask_safe {trees : List Sample} {w : W} {ls : List Link} {j : Nat}
    (h : (mask trees w ls).testBit j = true) :
    ∃ t, trees[j]? = some t ∧ w ∈ t.leaves := by
  induction ls with
  | nil => simp [mask,Nat.zero_testBit] at h
  | cons link ls ih =>
    rw [mask] at h
    split at h
    · rename_i he
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with rfl | h'
      · unfold hit at he
        split at he
        · contradiction
        · rename_i t ht
          exact ⟨t,ht,List.mem_of_getElem? (beq_iff_eq.mp he)⟩
      · exact ih h'
    · exact ih h

private theorem some_bit (x : Nat) (hx : x ≠ 0) : ∃ i, x.testBit i = true := by
  have test (n : Nat) : (∃ i, x.testBit i = true) ∨ (∀ i < n, x.testBit i = false) := by
    induction n with
    | zero => exact .inr (by intros; omega)
    | succ n ih =>
      rcases ih with h | h
      · exact .inl h
      cases he : x.testBit n with
      | true => exact .inl ⟨n,he⟩
      | false =>
        refine .inr (fun i hi => ?_)
        by_cases e : i = n
        · exact e.symm ▸ he
        · exact h _ (by omega)
  rcases test x with h | h
  · exact h
  · apply False.elim
    apply hx
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < x
    · exact h i hi
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)

private theorem shared {trees : List Sample} {rows : List Row}
    (hi : intersect (masks trees rows) = true)
    {u v : W} (hu : u ∈ rows.map Prod.fst) (hv : v ∈ rows.map Prod.fst) :
    ∃ t ∈ trees, u ∈ t.leaves ∧ v ∈ t.leaves := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
  have row (z : Row) (hz : z ∈ rows) : mask trees z.1 z.2 ∈ masks trees rows :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hi _ (row r hr)) _ (row s hs)
  have e : mask trees r.1 r.2 &&& mask trees s.1 s.2 ≠ 0 := by
    simpa using h
  obtain ⟨i,hi⟩ := some_bit _ e
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  obtain ⟨t,ht,hu⟩ := mask_safe hi.1
  obtain ⟨t',ht',hv⟩ := mask_safe hi.2
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  exact ⟨_,List.mem_of_getElem? ht,hu,hv⟩

theorem complete {trees : List Sample} {rows : List Row}
    (allProfiles : trees.all (fun t => profileCheck t.leaves) = true)
    (allWords : rows.map Prod.fst = words)
    (meets : intersect (masks trees rows) = true)
    (u v : W) (hu : u ∈ words) (hv : v ∈ words) : FiniteCompletion [u,v] := by
  rw [← allWords] at hu hv
  obtain ⟨t,ht,hu,hv⟩ := shared meets hu hv
  refine t.completes (List.all_eq_true.mp allProfiles t ht) ?_
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact hu
  · exact hv

end Profile.Cover
