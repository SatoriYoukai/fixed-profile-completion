import Profile.Triple
import Profile.Data

/-!
# Three prescribed words are necessary and sufficient

The table is the literal 111-word binary language in
`Schutzenberger.Witness`. A subset is represented by a duplicate-free
list of its members. The two directions concern exactly the same
histogram at every length, including zero counts beyond length 15.
-/

namespace Profile

open Schutzenberger

def Prescribed (xs : List W) : Prop := xs.Nodup ∧ xs ⊆ words

def triple : List W := [[a,a],[a,a,b,b],[a,b,b,a,a]]

theorem triple_prescribed : Prescribed triple := by
  refine ⟨by decide,?_⟩
  intro w hw
  exact (show ∀ w ∈ triple, w ∈ words by decide +kernel) w hw

theorem triple_impossible : ¬ Completable triple := by
  rintro ⟨D,hD,hp,hw,P,S,f⟩
  exact triple_obstruction hp hD.2.1 (hw _ (by decide)) (hw _ (by decide))
    (hw _ (by decide)) P S f

theorem every_pair (u v : W) (hu : code u) (hv : code v) : FiniteCompletion [u,v] :=
  Data.pair u v hu hv

private theorem restrict_completion {xs ys : List W} (h : FiniteCompletion xs) (hy : ys ⊆ xs) :
    FiniteCompletion ys := by
  obtain ⟨D,hD,hp,hw,hf⟩ := h
  exact ⟨D,hD,hp,fun _ hm => hw _ (hy hm),hf⟩

theorem up_to_two (xs : List W) (h : xs ⊆ words) (hn : xs.length < 3) :
    FiniteCompletion xs := by
  match xs with
  | [] =>
    exact restrict_completion (every_pair [a,a] [a,a] (by decide) (by decide)) (by simp)
  | [u] =>
    have hu := h (List.mem_cons_self (a := u))
    exact restrict_completion (every_pair u u hu hu) (by simp)
  | [u,v] => exact every_pair u v (h (by simp)) (h (by simp))
  | _ :: _ :: _ :: _ => exact False.elim (by simp only [List.length_cons] at hn; omega)

/-- Sharp minimum over subsets of the specified table. The minimum is
taken against all factors, even infinite ones. The positive direction
was proved with finite factors in `up_to_two`. -/
theorem minimum_three :
    (∃ xs, Prescribed xs ∧ xs.length = 3 ∧ ¬ Completable xs) ∧
    (∀ xs, Prescribed xs → xs.length < 3 → Completable xs) :=
  ⟨⟨triple,triple_prescribed,rfl,triple_impossible⟩,
    fun xs h hn => (up_to_two xs h.2 hn).forget⟩

/-- The 13-word construction in the note. The root has children
aa, ab, bb, baa, bab. Exactly bb and baa branch once more. -/
def freeSample : Sample :=
  ⟨.free,fun j => if j.val = 2 ∨ j.val = 3 then .fork (fun _ => .tip) else .tip,false⟩

theorem unrestricted_example :
    ∃ ds : List W, ds.Nodup ∧ ds.length = 13 ∧
      FiniteMaximalCode (listed ds) ∧ (∀ w ∈ triple, w ∈ ds) ∧
      HasFiniteFactorization (listed ds) := by
  obtain ⟨hn,p,s,h⟩ := freeSample.certified
  exact ⟨freeSample.leaves,hn,by decide +kernel,h.maximal,by decide +kernel,
    _,_,finite_listed p,finite_listed s,h.factorizes⟩

end Profile
