import Profile.Shapes

/-!
# Finite certificates

Each entry gives a block alphabet, a full tree shape and an orientation.
Only the length profile and coverage of prescribed words require
finite checks. Decodability, maximality, and the unique decomposition
of every binary word follow from the general tree theorems.
-/

namespace Profile

open Schutzenberger

inductive Alphabet where
  | A
  | X
  | Y
  | free

def Alphabet.blocks : Alphabet → List W
  | .A => [[a],[b]]
  | .X => [[b],[a,a],[a,b]]
  | .Y => [[a],[b,a],[b,b]]
  | .free => [[a,a],[a,b],[b,b],[b,a,a],[b,a,b]]

def Alphabet.ends : Alphabet → List W
  | .A => [[]]
  | .X => [[],[a]]
  | .Y => [[],[b]]
  | .free => [[],[a],[b],[b,a]]

theorem Alphabet.valid (abc : Alphabet) : Blocks abc.blocks abc.ends := by
  cases abc <;> constructor <;> decide +kernel

/-- One full tree, with a nonleaf root. The final flag reverses all
words and interchanges the roles of the end factors. -/
structure Sample where
  abc : Alphabet
  child : Fin abc.blocks.length → Shape abc.blocks.length
  flip : Bool

def Sample.leaves (c : Sample) : List W :=
  let raw := labels (crown c.abc.blocks c.child) false
  if c.flip then flipWords raw else raw

theorem Sample.certified (c : Sample) :
    c.leaves.Nodup ∧ ∃ p s : List W, Exact c.leaves p s := by
  have h := c.abc.valid
  have hn := labels_nodup h [] (.fork c.child) false
  have ht := exact_tree h (tree_of_shape h c.child)
  unfold Sample.leaves
  dsimp only
  split
  · exact ⟨nodup_map hn List.reverse (fun _ _ e => by
      simpa only [List.reverse_reverse] using congrArg List.reverse e),_,_,ht.flip⟩
  · exact ⟨hn,_,_,ht⟩

def profileCheck (ds : List W) : Bool :=
  ds.all (fun w => decide (w.length ≤ 15)) &&
  (List.range 16).all (fun j => mult ds j == H j)

theorem profileCheck_sound {ds : List W} (hn : ds.Nodup) (h : profileCheck ds = true) :
    HasProfile (listed ds) := by
  refine ⟨ds,hn,fun _ => Iff.rfl,?_⟩
  obtain ⟨hl,hc⟩ := Bool.and_eq_true_iff.mp h
  intro n
  by_cases hlt : n < 16
  · exact beq_iff_eq.mp (List.all_eq_true.mp hc n (List.mem_range.mpr hlt))
  · have hnone : (ds.filter fun w => w.length == n) = [] := by
      cases hf : ds.filter (fun w => w.length == n) with
      | nil => rfl
      | cons w ws =>
        have hm : w ∈ ds.filter (fun w => w.length == n) := by rw [hf]; exact List.mem_cons_self
        obtain ⟨hw,he⟩ := List.mem_filter.mp hm
        have hw' : w.length ≤ 15 := of_decide_eq_true (List.all_eq_true.mp hl w hw)
        have hwl : w.length = n := beq_iff_eq.mp he
        exact False.elim (hlt (by omega))
    unfold mult H
    rw [hnone, List.getElem?_eq_none (by change 16 ≤ n; omega)]
    rfl

theorem source_profile : HasProfile code :=
  profileCheck_sound (ds := words) (by decide +kernel) (by decide +kernel)

/-- Arbitrary factors are allowed in the problem. -/
def Completable (xs : List W) : Prop :=
  ∃ D : Lang, FiniteMaximalCode D ∧ HasProfile D ∧ (∀ w ∈ xs, D w) ∧
    ∃ P S : Lang, Factorizes D P S

/-- The constructed completions even come with finite factors. -/
def FiniteCompletion (xs : List W) : Prop :=
  ∃ D : Lang, FiniteMaximalCode D ∧ HasProfile D ∧ (∀ w ∈ xs, D w) ∧
    HasFiniteFactorization D

theorem FiniteCompletion.forget {xs : List W} (h : FiniteCompletion xs) : Completable xs := by
  obtain ⟨D,hD,hp,hx,P,S,_,_,f⟩ := h
  exact ⟨D,hD,hp,hx,P,S,f⟩

theorem Sample.completes (c : Sample) (hc : profileCheck c.leaves = true)
    {xs : List W} (hx : xs ⊆ c.leaves) : FiniteCompletion xs := by
  obtain ⟨hn,p,s,h⟩ := c.certified
  exact ⟨_,h.maximal,profileCheck_sound hn hc,fun _ hw => hx hw,
    _,_,finite_listed p,finite_listed s,h.factorizes⟩

end Profile
