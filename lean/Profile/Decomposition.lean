import Profile.Counting

/-!
# Length equation for arbitrary factors

A length-n word has a unique expression s · flatten(xs) · p, where
xs is a parse in D. If the parse is empty, record (s,p). Otherwise
remove its first codeword d and record (d,remaining word). Reinserting
d in the unique decomposition of the remaining word inverts this step.
Hence (S * P)(n) + (D * allWords)(n) = 2^n for the length counts.
Neither side factor is assumed decidable or finite.
-/

namespace Profile

open Schutzenberger

variable {D P S : Lang}

theorem star_nil : Star D [] := ⟨[], by simp [Parses], rfl⟩

theorem star_one {w : W} (h : D w) : Star D w :=
  ⟨[w], by simpa [Parses] using h, by simp⟩

theorem factor_nil (f : Factorizes D P S) : S [] ∧ P [] := by
  obtain ⟨s,x,p,⟨hs,_,hp,he⟩,_⟩ := f []
  obtain ⟨hsx,rfl⟩ := List.append_eq_nil_iff.mp he
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hsx
  exact ⟨hs,hp⟩

theorem factor_inj (f : Factorizes D P S) {w s x p s' x' p' : W}
    (h : Split D P S w s x p) (k : Split D P S w s' x' p') :
    s = s' ∧ x = x' ∧ p = p' := by
  obtain ⟨_,_,_,_,hu⟩ := f w
  obtain ⟨rfl,rfl,rfl⟩ := hu _ _ _ h
  exact hu _ _ _ k |>.imp Eq.symm (And.imp Eq.symm Eq.symm)

theorem factor_em (f : Factorizes D P S) (w : W) : (S w ∨ ¬S w) ∧ (P w ∨ ¬P w) := by
  obtain ⟨sn,pn⟩ := factor_nil f
  obtain ⟨s,x,p,⟨hs,hx,hp,he⟩,hu⟩ := f w
  constructor
  · by_cases h : w = s
    · exact Or.inl (h.symm ▸ hs)
    · exact Or.inr (fun hw => h (hu w [] [] ⟨hw,star_nil,pn,by simp⟩).1)
  · by_cases h : w = p
    · exact Or.inl (h.symm ▸ hp)
    · exact Or.inr (fun hw => h (hu [] [] w ⟨sn,star_nil,hw,rfl⟩).2.2)

theorem parses_cons {c : W} {cs : List W} :
    Parses D (c :: cs) ↔ D c ∧ Parses D cs := by
  simp [Parses]

private abbrev Tag := Sum (W × W) (W × W)

private def record (s : W) (cs : List W) (p : W) : Tag :=
  match cs with
  | [] => .inl (s,p)
  | c :: rest => .inr (c,s ++ rest.flatten ++ p)

private def relates (D P S : Lang) (t : Tag) (w : W) : Prop :=
  ∃ (s : W) (cs : List W) (p : W), S s ∧ Parses D cs ∧ P p ∧
    s ++ cs.flatten ++ p = w ∧ record s cs p = t

private theorem record_unique (f : Factorizes D P S) (hc : IsCode D)
    (t t' : Tag) (w : W) (h : relates D P S t w) (k : relates D P S t' w) : t = t' := by
  obtain ⟨s,cs,p,hs,hc1,hp,he,rfl⟩ := h
  obtain ⟨s',cs',p',hs',hc2,hp',he',rfl⟩ := k
  obtain ⟨rfl,hx,rfl⟩ := factor_inj f
    (show Split D P S w s cs.flatten p from ⟨hs,⟨cs,hc1,rfl⟩,hp,he⟩)
    (show Split D P S w s' cs'.flatten p' from ⟨hs',⟨cs',hc2,rfl⟩,hp',he'⟩)
  rw [hc.2 cs cs' hc1 hc2 hx]

private theorem word_unique (f : Factorizes D P S)
    (w w' : W) (t : Tag) (h : relates D P S t w) (k : relates D P S t w') : w = w' := by
  obtain ⟨s,cs,p,hs,hc,hp,rfl,rfl⟩ := h
  obtain ⟨s',cs',p',hs',hc',hp',rfl,he⟩ := k
  cases cs <;> cases cs' <;> simp only [record, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq] at he
  · obtain ⟨rfl,rfl⟩ := he
    rfl
  · rename_i c cs c' cs'
    obtain ⟨rfl,he⟩ := he
    obtain ⟨rfl,hx,rfl⟩ := factor_inj f
      (show Split D P S _ s' cs'.flatten p' from
        ⟨hs',⟨cs',(parses_cons.mp hc').2,rfl⟩,hp',he⟩)
      (show Split D P S _ s cs.flatten p from
        ⟨hs,⟨cs,(parses_cons.mp hc).2,rfl⟩,hp,rfl⟩)
    simp only [List.flatten_cons, hx]

private def tags (U V E : Nat → List W) (n : Nat) : List Tag :=
  (pairsAt U V n).map Sum.inl ++ (pairsAt E binary n).map Sum.inr

private theorem all_layers (N : Nat) : Layers (fun _ => True) binary N :=
  fun i _ => ⟨nodup_binary i, fun w => by simp⟩

variable {N n : Nat} {U V E : Nat → List W}

private theorem tags_nodup (u : Layers S U N) (v : Layers P V N)
    (e : Layers D E N) (hn : n ≤ N) : (tags U V E n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_map (nodup_pairsAt u v hn) Sum.inl (fun _ _ h => Sum.inl.inj h),
    nodup_map (nodup_pairsAt e (all_layers N) hn) Sum.inr (fun _ _ h => Sum.inr.inj h), ?_⟩
  intro x hx y hy he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  contradiction

private theorem tags_left (u : Layers S U N) (v : Layers P V N)
    (hn : n ≤ N) (s p : W) :
    Sum.inl (s,p) ∈ tags U V E n ↔ S s ∧ P p ∧ s.length + p.length = n := by
  simp [tags, mem_pairsAt u v hn]

private theorem tags_right (e : Layers D E N) (hn : n ≤ N) (c y : W) :
    Sum.inr (c,y) ∈ tags U V E n ↔ D c ∧ c.length + y.length = n := by
  simp [tags, mem_pairsAt e (all_layers N) hn]

private theorem tags_total (f : Factorizes D P S) (u : Layers S U N)
    (v : Layers P V N) (e : Layers D E N) (hn : n ≤ N) :
    ∀ t ∈ tags U V E n, ∃ w ∈ binary n, relates D P S t w := by
  rintro (⟨s,p⟩ | ⟨c,y⟩) ht
  · obtain ⟨hs,hp,hl⟩ := (tags_left u v hn _ _).mp ht
    exact ⟨s ++ p, by simp [hl], s,[],p,hs,by simp [Parses],hp,by simp,rfl⟩
  · obtain ⟨hc,hl⟩ := (tags_right e hn _ _).mp ht
    obtain ⟨s,x,p,⟨hs,⟨cs,hcs,rfl⟩,hp,rfl⟩,_⟩ := f y
    refine ⟨s ++ (c :: cs).flatten ++ p, ?_, s,c :: cs,p,hs,
      parses_cons.mpr ⟨hc,hcs⟩,hp,rfl,rfl⟩
    simp only [mem_binary, List.flatten_cons, List.length_append] at hl ⊢
    omega

private theorem words_total (f : Factorizes D P S) (u : Layers S U N)
    (v : Layers P V N) (e : Layers D E N) (hn : n ≤ N) :
    ∀ w ∈ binary n, ∃ t ∈ tags U V E n, relates D P S t w := by
  intro w hw
  obtain ⟨s,x,p,⟨hs,⟨cs,hcs,rfl⟩,hp,rfl⟩,_⟩ := f w
  refine ⟨record s cs p, ?_, s,cs,p,hs,hcs,hp,rfl,rfl⟩
  cases cs with
  | nil =>
    exact (tags_left u v hn _ _).mpr ⟨hs,hp, by simpa using hw⟩
  | cons c cs =>
    refine (tags_right e hn _ _).mpr ⟨(parses_cons.mp hcs).1, ?_⟩
    simp only [mem_binary, List.flatten_cons, List.length_append] at hw ⊢
    omega

theorem length_equation (f : Factorizes D P S) (hc : IsCode D)
    (u : Layers S U N) (v : Layers P V N) (e : Layers D E N) (hn : n ≤ N) :
    conv (counts U) (counts V) n + conv (counts E) (fun i => 2 ^ i) n = 2 ^ n := by
  have ht : (tags U V E n).length = (binary n).length := Nat.le_antisymm
    (length_le_rel (tags_nodup u v e hn) (relates D P S)
      (tags_total f u v e hn) (record_unique f hc))
    (length_le_rel (nodup_binary n) (fun w t => relates D P S t w)
      (words_total f u v e hn) (word_unique f))
  have hbin : counts binary = fun i => 2 ^ i := funext length_binary
  simpa only [tags, List.length_append, List.length_map, length_pairsAt,
    hbin, length_binary] using ht

theorem profile_equation (f : Factorizes D P S) (hc : IsCode D) (hD : HasProfile D)
    (u : Layers S U 15) (v : Layers P V 15) :
    ∀ i, i ≤ 15 → conv (counts U) (counts V) i = R i := by
  obtain ⟨E,e,he⟩ := profile_layers hD 15
  have calcH : ∀ j : Fin 16,
      R j.val + conv H (fun i => 2 ^ i) j.val = 2 ^ j.val := by decide +kernel
  intro i hi
  have h := length_equation f hc u v e hi
  rw [he] at h
  exact Nat.add_right_cancel (h.trans (calcH ⟨i,by omega⟩).symm)

end Profile
