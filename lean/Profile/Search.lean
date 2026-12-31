import Profile.Counting

/-!
# A bounded arithmetic implication

At depth i the lists x,y contain coefficients in degrees 0 through i-1.
The missing part of the next coefficient is u(i)+v(i). We try every
such split and prune only when nonnegative terms already overshoot a
known coefficient. A branch may return early once it has the short
coefficient pattern needed in the word argument.
-/

namespace Profile.Search

def at0 (xs : List Nat) (j : Nat) : Nat := xs[j]?.getD 0

def Fits (x : List Nat) (u : Nat → Nat) (i : Nat) : Prop :=
  x.length = i ∧ ∀ j, j < i → at0 x j = u j

variable {x y : List Nat} {u v : Nat → Nat} {i : Nat}

private theorem fits_next (h : Fits x u i) : Fits (x ++ [u i]) u (i+1) := by
  obtain ⟨hx,h⟩ := h
  refine ⟨by simp [hx], ?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j
    unfold at0
    rw [List.getElem?_append_right (Nat.le_of_eq hx), hx, Nat.sub_self]
    rfl
  · unfold at0
    rw [List.getElem?_append_left (by omega)]
    exact h j (by omega)

private theorem at0_out (h : Fits x u i) (j : Nat) (hj : i ≤ j) : at0 x j = 0 := by
  unfold at0
  rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_of_eq h.1) hj)]
  rfl

private theorem at0_le (h : Fits x u i) (j : Nat) : at0 x j ≤ u j := by
  by_cases hj : j < i
  · exact Nat.le_of_eq (h.2 j hj)
  · rw [at0_out h j (by omega)]
    exact Nat.zero_le _

private theorem map_sum_le (l : List Nat) {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h j) ih

private theorem conv_le (hx : Fits x u i) (hy : Fits y v i) (j : Nat) :
    conv (at0 x) (at0 y) j ≤ conv u v j :=
  map_sum_le _ (fun k => Nat.mul_le_mul (at0_le hx k) (at0_le hy (j-k)))

private theorem next_coeff (hx : Fits x u i) (hy : Fits y v i)
    (h0 : u 0 = 1) (k0 : v 0 = 1) (hi : 0 < i) :
    conv u v i = conv (at0 x) (at0 y) i + (u i + v i) := by
  cases i with
  | zero => omega
  | succ i =>
    have middle :
        ((List.range i).map (fun j => u (j+1) * v (i+1-(j+1)))) =
        ((List.range i).map (fun j => at0 x (j+1) * at0 y (i+1-(j+1)))) := by
      apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      rw [hx.2 _ (by omega), hy.2 _ (by omega)]
    unfold conv
    rw [List.range_succ, List.range_succ_eq_map (n := i)]
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def,
      List.sum_append, List.sum_cons, List.map_nil, List.sum_nil,
      Nat.sub_zero, Nat.sub_self, h0, k0, at0_out hx _ (Nat.le_refl _),
      at0_out hy _ (Nat.le_refl _), Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero]
    simp only [Nat.succ_eq_add_one]
    rw [middle]
    omega

def short (u v : Nat → Nat) : Bool :=
  u 2 == 0 || (v 1 ≤ 1 && v 2 == 0 && v 3 == 0)

/-- Test only the possible nonzero higher degrees up to 15. -/
def feasible (i : Nat) (x y : List Nat) : Bool :=
  (List.range' (i+1) (min i (15-i))).all fun j =>
    decide (conv (at0 x) (at0 y) j ≤ R j)

def search : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, x, y => short (at0 x) (at0 y)
  | steps+1, i, x, y =>
    if i ≥ 4 && short (at0 x) (at0 y) then true else
      let m := R i - conv (at0 x) (at0 y) i
      (List.range (m+1)).all fun a =>
        let x' := x ++ [a]
        let y' := y ++ [m-a]
        !feasible i x' y' || search steps (i+1) x' y'

private theorem short_of_fits (hx : Fits x u i) (hy : Fits y v i) (hi : 4 ≤ i)
    (h : short (at0 x) (at0 y) = true) : short u v = true := by
  unfold short at *
  rwa [hx.2 2 (by omega), hy.2 1 (by omega), hy.2 2 (by omega), hy.2 3 (by omega)] at h

private theorem search_sound (eq : ∀ j, j ≤ 15 → conv u v j = R j)
    (h0 : u 0 = 1) (k0 : v 0 = 1) (steps : Nat)
    (hx : Fits x u i) (hy : Fits y v i) (hi : 0 < i)
    (endLo : 4 ≤ i + steps) (endHi : i + steps ≤ 16)
    (h : search steps i x y = true) : short u v = true := by
  induction steps generalizing i x y with
  | zero => exact short_of_fits hx hy (by omega) h
  | succ steps ih =>
    rw [search] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact short_of_fits hx hy he.1 he.2
    · have hnext := next_coeff hx hy h0 k0 hi
      rw [eq i (by omega)] at hnext
      let m := R i - conv (at0 x) (at0 y) i
      have hm : m = u i + v i := by unfold m; omega
      have hx' := fits_next hx
      have hy' := fits_next hy
      have hf : feasible i (x ++ [u i]) (y ++ [v i]) = true := by
        apply List.all_eq_true.mpr
        intro j hj
        obtain ⟨k,hk,rfl⟩ := List.mem_range'.mp hj
        simp only [Nat.one_mul, decide_eq_true_eq]
        have hk' := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
        rw [← eq _ (by omega)]
        exact conv_le hx' hy' _
      have hn := List.all_eq_true.mp h (u i) (List.mem_range.mpr
        (show u i < m + 1 by omega))
      have hm' : R i - conv (at0 x) (at0 y) i - u i = v i := by omega
      simp only [hm', hf, Bool.not_true, Bool.false_or] at hn
      exact ih hx' hy' (by omega) (by omega) (by omega) hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checked : search 12 1 [1] [1] = true := by decide +kernel

theorem short_coefficients (eq : ∀ j, j ≤ 15 → conv u v j = R j) :
    u 2 = 0 ∨ (v 1 ≤ 1 ∧ v 2 = 0 ∧ v 3 = 0) := by
  have h : u 0 * v 0 = 1 := by
    have hz := eq 0 (by decide)
    change u 0 * v 0 + 0 = 1 at hz
    exact hz
  have h0 := Nat.eq_one_of_mul_eq_one_right h
  have k0 := Nat.eq_one_of_mul_eq_one_left h
  have first (f : Nat → Nat) (hf : f 0 = 1) : Fits [1] f 1 := by
    refine ⟨rfl, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst j
    exact hf.symm
  have hs := search_sound eq h0 k0 12 (first u h0) (first v k0)
    (by decide) (by decide) (by decide) checked
  simpa [short, and_assoc] using hs

end Profile.Search
