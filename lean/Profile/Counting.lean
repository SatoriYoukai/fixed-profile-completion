import Schutzenberger.Witness
import Schutzenberger.Bijection

/-!
# Counting by length

Only finite lists and relations are used. In particular a predicate on
words need not be decidable or globally finite in order to admit the
bounded enumerations used below.
-/

namespace Profile

open Schutzenberger

abbrev W := Word Bool
abbrev Lang := Language Bool

variable {α β : Type}

theorem nodup_map_on {xs : List α} (h : xs.Nodup) (f : α → β)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {_ _} hx hy hne he => hne (hinj _ hx _ hy he)) h)

theorem nodup_map {xs : List α} (h : xs.Nodup) (f : α → β) (hinj : Function.Injective f) :
    (xs.map f).Nodup :=
  nodup_map_on h f (fun _ _ _ _ h => hinj h)

/-- Relational pigeonhole principle. Neither choice nor a decision
procedure for the relation is needed. -/
theorem length_le_rel {xs : List α} {ys : List β} (hn : xs.Nodup) (R : α → β → Prop)
    (total : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (inj : ∀ x x' y, R x y → R x' y → x = x') :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨b, hb, hr⟩ := total a List.mem_cons_self
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
    have ht : ∀ x ∈ xs, ∃ y ∈ l ++ r, R x y := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := total x (List.mem_cons_of_mem a hx)
      refine ⟨y, ?_, hxy⟩
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with h | rfl | h
      · exact .inl h
      · exact False.elim (na (inj x a _ hxy hr ▸ hx))
      · exact .inr h
    have hl := ih hn ht
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega

def cart (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

@[simp] theorem mem_cart {xs : List α} {ys : List β} {a : α} {b : β} :
    (a, b) ∈ cart xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [cart]

@[simp] theorem length_cart (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons x xs ih =>
    unfold cart at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem nodup_cart {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cart xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun x _ => nodup_map hy (Prod.mk x) (fun _ _ h => (Prod.mk.inj h).2)
  · refine List.Pairwise.imp (fun {x x'} hne u hu v hv he => ?_) hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact hne (Prod.mk.inj he).1

/-- All binary words of length n. -/
def binary : Nat → List W
  | 0 => [[]]
  | n + 1 => (binary n).map (a :: ·) ++ (binary n).map (b :: ·)

theorem range_nodup {n : Nat} : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro i hi j hj he
    obtain rfl := List.mem_singleton.mp hj
    exact Nat.ne_of_lt (List.mem_range.mp hi) he

@[simp] theorem mem_binary (w : W) (n : Nat) : w ∈ binary n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [binary]
  | succ n ih =>
    cases w with
    | nil => simp [binary, -Nat.right_eq_add] <;> omega
    | cons c w => cases c <;> simp [binary, a, b, ih]

theorem nodup_binary (n : Nat) : (binary n).Nodup := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary, List.nodup_append]
    refine ⟨nodup_map ih _ (fun _ _ h => (List.cons.inj h).2),
      nodup_map ih _ (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro u hu v hv he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact Bool.false_ne_true (List.cons.inj he).1

@[simp] theorem length_binary (n : Nat) : (binary n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binary, ih, Nat.pow_succ, Nat.mul_two]

def mult (xs : List W) (n : Nat) : Nat :=
  (xs.filter fun w => w.length == n).length

def H (n : Nat) : Nat :=
  [0,0,1,0,7,5,2,7,10,7,8,10,4,18,24,8][n]?.getD 0

def R (n : Nat) : Nat :=
  [1,2,3,6,5,5,8,9,8,9,10,10,16,14,4][n]?.getD 0

/-- Exact histogram at every length, using a duplicate-free enumeration
of the entire language. -/
def HasProfile (D : Lang) : Prop :=
  ∃ ds : List W, ds.Nodup ∧ (∀ w, D w ↔ w ∈ ds) ∧ ∀ n, mult ds n = H n

def Layers (L : Lang) (E : Nat → List W) (N : Nat) : Prop :=
  ∀ i, i ≤ N → (E i).Nodup ∧ ∀ w, w ∈ E i ↔ L w ∧ w.length = i

def counts (E : Nat → List W) (i : Nat) := (E i).length

theorem profile_layers {D : Lang} (h : HasProfile D) (N : Nat) :
    ∃ E, Layers D E N ∧ counts E = H := by
  obtain ⟨ds, hn, hm, hc⟩ := h
  refine ⟨fun i => ds.filter (fun w => w.length == i), ?_, funext hc⟩
  exact fun i _ => ⟨List.Pairwise.filter _ hn, fun w => by simp [hm]⟩

private theorem layer_exists (L : Lang) (h : ∀ w, L w ∨ ¬ L w)
    (xs : List W) (hn : xs.Nodup) :
    ∃ ys : List W, ys.Nodup ∧ ∀ w, w ∈ ys ↔ L w ∧ w ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨ys, hy, hm⟩ := ih hn
    rcases h x with h' | h'
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨fun he => hx ((hm _).mp he).2, hy⟩, ?_⟩
      intro w
      simp only [List.mem_cons, hm]
      constructor
      · rintro (rfl | ⟨hw, hw'⟩)
        · exact ⟨h', .inl rfl⟩
        · exact ⟨hw, .inr hw'⟩
      · rintro ⟨hw, rfl | hw'⟩
        · exact .inl rfl
        · exact .inr ⟨hw, hw'⟩
    · refine ⟨ys, hy, ?_⟩
      intro w
      rw [hm, List.mem_cons]
      exact and_congr_right fun hw =>
        ⟨Or.inr, fun he => he.resolve_left (fun e => h' (e ▸ hw))⟩

theorem layers_exist (L : Lang) (h : ∀ w, L w ∨ ¬ L w) (N : Nat) :
    ∃ E, Layers L E N := by
  have one (i : Nat) : ∃ ys : List W,
      ys.Nodup ∧ ∀ w, w ∈ ys ↔ L w ∧ w.length = i := by
    simpa only [mem_binary] using layer_exists L h (binary i) (nodup_binary i)
  induction N with
  | zero =>
    obtain ⟨ys, hy⟩ := one 0
    refine ⟨fun _ => ys, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst i
    exact hy
  | succ N ih =>
    obtain ⟨E, he⟩ := ih
    obtain ⟨ys, hy⟩ := one (N+1)
    refine ⟨fun i => if i = N+1 then ys else E i, fun i hi => ?_⟩
    by_cases h' : i = N+1
    · subst i
      simp only [if_true]
      exact hy
    · simp only [if_neg h']
      exact he i (by omega)

def conv (u v : Nat → Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map fun i => u i * v (n-i)).sum

def pairsAt (E F : Nat → List W) (n : Nat) : List (W × W) :=
  (List.range (n+1)).flatMap fun i => cart (E i) (F (n-i))

theorem length_pairsAt (E F : Nat → List W) (n : Nat) :
    (pairsAt E F n).length = conv (counts E) (counts F) n := by
  simp [pairsAt, List.length_flatMap, conv, counts]

theorem mem_pairsAt {L K : Lang} {E F : Nat → List W} {n N : Nat}
    (e : Layers L E N) (f : Layers K F N) (hn : n ≤ N) (x y : W) :
    (x, y) ∈ pairsAt E F n ↔ L x ∧ K y ∧ x.length + y.length = n := by
  simp only [pairsAt, List.mem_flatMap, List.mem_range, mem_cart]
  constructor
  · rintro ⟨i, hi, hx, hy⟩
    obtain ⟨hl, hu⟩ := (e i (by omega)).2 x |>.mp hx
    obtain ⟨hk, hv⟩ := (f (n-i) (by omega)).2 y |>.mp hy
    exact ⟨hl, hk, by omega⟩
  · rintro ⟨hl, hk, hs⟩
    exact ⟨x.length, by omega, ((e x.length (by omega)).2 x).mpr ⟨hl, rfl⟩,
      ((f _ (by omega)).2 _).mpr ⟨hk, by omega⟩⟩

theorem nodup_pairsAt {L K : Lang} {E F : Nat → List W} {n N : Nat}
    (e : Layers L E N) (f : Layers K F N) (hn : n ≤ N) :
    (pairsAt E F n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    have hi' := List.mem_range.mp hi
    exact nodup_cart (e i (by omega)).1 (f (n-i) (by omega)).1
  · refine List.Pairwise.imp_of_mem (fun {i j} hi hj hne u hu v hv eq => ?_) range_nodup
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    subst v
    obtain ⟨x,y⟩ := u
    have h1 := (((e i (by omega)).2 x).mp (mem_cart.mp hu).1).2
    have h2 := (((e j (by omega)).2 x).mp (mem_cart.mp hv).1).2
    exact hne (h1.symm.trans h2)

end Profile
