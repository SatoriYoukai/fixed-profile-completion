import Profile.Decomposition
import Profile.Search

/-!
# The three prescribed words

The probes bb, abb and a have no codeword as an infix. Their splits
therefore have empty middle. We use this directly, without assuming
a classification of the completions or finiteness of the factors.
-/

namespace Profile

open Schutzenberger

variable {D P S : Lang}

private theorem positive_count {L : Lang} {E : Nat → List W} {w : W}
    (e : Layers L E 15) (hw : L w) (hl : w.length ≤ 15) : 0 < counts E w.length :=
  List.length_pos_iff.mpr (List.ne_nil_of_mem (((e _ hl).2 _).mpr ⟨hw,rfl⟩))

private theorem at_most_one {L : Lang} {E : Nat → List W} {i : Nat}
    (e : Layers L E 15) (hi : i ≤ 15) (h : counts E i ≤ 1)
    {x y : W} (hx : L x) (hy : L y) (hl : x.length = i) (hk : y.length = i) : x = y := by
  have mx := ((e i hi).2 x).mpr ⟨hx,hl⟩
  have my := ((e i hi).2 y).mpr ⟨hy,hk⟩
  by_cases he : x = y
  · exact he
  have hn : [x,y].Nodup := by simp [he]
  have hsub : [x,y] ⊆ E i := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mx
    · exact my
  exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (length_le_rel hn (ys := E i)
    Eq (fun z hz => ⟨z,hsub hz,rfl⟩) (fun _ _ _ h k => h.trans k.symm)) h))

private theorem no_infix (h : HasProfile D) (aa : D [a,a])
    {w : W} (hw : D w) (hf : w <:+: [a,b,b]) : False := by
  obtain ⟨E,e,he⟩ := profile_layers h 15
  have hl : w.length ≤ 3 := hf.length_le
  have hp := positive_count e hw (by omega)
  rw [he] at hp
  have two : w.length = 2 := by
    have hcheck : ∀ n : Fin 4, 0 < H n.val → n.val = 2 := by decide
    exact hcheck ⟨w.length,by omega⟩ hp
  have hw' := at_most_one e (i := 2) (by decide) (by rw [he]; decide) hw aa two rfl
  exact (show ¬ [a,a] <:+: [a,b,b] by decide) (hw' ▸ hf)

private def cuts (w : W) : List (W × W) :=
  (List.range (w.length+1)).map fun n => (w.take n,w.drop n)

private theorem probe (h : HasProfile D) (aa : D [a,a]) (f : Factorizes D P S)
    (w : W) (hw : w <:+: [a,b,b]) : ∃ s p, S s ∧ P p ∧ (s,p) ∈ cuts w := by
  obtain ⟨s,x,p,⟨hs,⟨cs,hcs,rfl⟩,hp,he⟩,_⟩ := f w
  cases cs with
  | nil =>
    have hsp : s ++ p = w := by simpa using he
    rw [← hsp]
    refine ⟨s,p,hs,hp,List.mem_map.mpr ⟨s.length,List.mem_range.mpr ?_,?_⟩⟩
    · simp only [List.length_append]; omega
    · rw [List.take_left, List.drop_left]
  | cons c cs =>
    have hcw : c <:+: w := ⟨s,cs.flatten ++ p, by
      simpa only [List.flatten_cons, List.append_assoc] using he⟩
    exact False.elim (no_infix h aa (parses_cons.mp hcs).1 (hcw.trans hw))

private theorem forced_bb (h : HasProfile D) (aa : D [a,a]) (aabb : D [a,a,b,b])
    (f : Factorizes D P S) : S [b,b] := by
  obtain ⟨sn,pn⟩ := factor_nil f
  have notP : ¬ P [b,b] := by
    intro hp
    have he := factor_inj f
      (show Split D P S [a,a,b,b] [] [a,a] [b,b] from ⟨sn,star_one aa,hp,rfl⟩)
      (show Split D P S [a,a,b,b] [] [a,a,b,b] [] from ⟨sn,star_one aabb,pn,rfl⟩)
    exact (by decide : ([a,a] : W) ≠ [a,a,b,b]) he.2.1
  obtain ⟨s,p,hs,hp,hm⟩ := probe h aa f [b,b] (by decide)
  change (s,p) ∈ [([],[b,b]),([b],[b]),([b,b],[])] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim (notP hp)
  · have he := factor_inj f
      (show Split D P S [b] [b] [] [] from ⟨hs,star_nil,pn,rfl⟩)
      (show Split D P S [b] [] [] [b] from ⟨sn,star_nil,hp,rfl⟩)
    exact False.elim (List.cons_ne_nil _ _ he.1)
  · exact hs

private theorem forced_abb (h : HasProfile D) (aa : D [a,a]) (f : Factorizes D P S)
    {V : Nat → List W} (v : Layers P V 15) (v1 : counts V 1 ≤ 1)
    (v2 : counts V 2 = 0) (v3 : counts V 3 = 0) : S [a,b,b] := by
  obtain ⟨_,pn⟩ := factor_nil f
  obtain ⟨s,p,hs,hp,hm⟩ := probe h aa f [a,b,b] (by decide)
  change (s,p) ∈ [([],[a,b,b]),([a],[b,b]),([a,b],[b]),([a,b,b],[])] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hc : 0 < counts V 3 := positive_count v hp (by decide)
    exact False.elim (Nat.ne_of_gt hc v3)
  · have hc : 0 < counts V 2 := positive_count v hp (by decide)
    exact False.elim (Nat.ne_of_gt hc v2)
  · obtain ⟨s,p,hs',hp',hm'⟩ := probe h aa f [a] (by decide)
    change (s,p) ∈ [([],[a]),([a],[])] at hm'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm'
    rcases hm' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim ((by decide : ([a] : W) ≠ [b])
        (at_most_one v (by decide) v1 hp' hp rfl rfl))
    · have he := factor_inj f
        (show Split D P S [a,b] [a,b] [] [] from ⟨hs,star_nil,pn,rfl⟩)
        (show Split D P S [a,b] [a] [] [b] from ⟨hs',star_nil,hp,rfl⟩)
      exact False.elim ((by decide : ([a,b] : W) ≠ [a]) he.1)
  · exact hs

/-- Even without assuming maximality, and allowing arbitrary languages
as factors, a code of this profile cannot contain these three words
and admit a unique decomposition of every binary word. -/
theorem triple_obstruction (h : HasProfile D) (hc : IsCode D)
    (aa : D [a,a]) (aabb : D [a,a,b,b]) (abbaa : D [a,b,b,a,a])
    (P S : Lang) : ¬ Factorizes D P S := by
  intro f
  obtain ⟨U,u⟩ := layers_exist S (fun w => (factor_em f w).1) 15
  obtain ⟨V,v⟩ := layers_exist P (fun w => (factor_em f w).2) 15
  rcases Search.short_coefficients (profile_equation f hc h u v) with hu | ⟨v1,v2,v3⟩
  · have hu' : 0 < counts U 2 := positive_count u (forced_bb h aa aabb f) (by decide)
    omega
  · have hs := forced_abb h aa f v v1 v2 v3
    obtain ⟨sn,pn⟩ := factor_nil f
    have he := factor_inj f
      (show Split D P S [a,b,b,a,a] [a,b,b] [a,a] [] from ⟨hs,star_one aa,pn,rfl⟩)
      (show Split D P S [a,b,b,a,a] [] [a,b,b,a,a] [] from ⟨sn,star_one abbaa,pn,rfl⟩)
    exact List.cons_ne_nil _ _ he.1

theorem triple_no_bijection (h : HasProfile D) (hc : IsCode D)
    (aa : D [a,a]) (aabb : D [a,a,b,b]) (abbaa : D [a,b,b,a,a])
    (P S : Lang) : ¬ (Function.Injective (concatenate D P S) ∧
      Function.Surjective (concatenate D P S)) :=
  fun k => triple_obstruction h hc aa aabb abbaa P S ((factorizes_iff_bijective D P S).mpr k)

end Profile
