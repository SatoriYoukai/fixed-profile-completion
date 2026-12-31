import Schutzenberger.Definitions

/-! Exact correspondence with the concatenation map on S × C* × P. -/

namespace Schutzenberger

universe u

variable {α : Type u}

/-- The three factors are words. In the middle we use the *language*
of codeword concatenations, not a chosen list of codewords. -/
abbrev Domain (C P S : Language α) :=
  {s : Word α // S s} × {x : Word α // Star C x} × {p : Word α // P p}

def concatenate (C P S : Language α) (t : Domain C P S) : Word α :=
  t.1.val ++ t.2.1.val ++ t.2.2.val

theorem factorizes_iff_bijective (C P S : Language α) :
    Factorizes C P S ↔
      Function.Injective (concatenate C P S) ∧ Function.Surjective (concatenate C P S) := by
  constructor
  · intro h
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx'⟩, ⟨p', hp'⟩⟩ he
      obtain ⟨u, v, z, _, unique⟩ := h (s ++ x ++ p)
      obtain ⟨rfl, rfl, rfl⟩ := unique s x p ⟨hs, hx, hp, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := unique s' x' p' ⟨hs', hx', hp', he.symm⟩
      rfl
    · intro w
      obtain ⟨s, x, p, ⟨hs, hx, hp, he⟩, _⟩ := h w
      exact ⟨⟨⟨s, hs⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩, he⟩
  · rintro ⟨hinj, hsurj⟩ w
    obtain ⟨⟨⟨s, hs⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩, he⟩ := hsurj w
    refine ⟨s, x, p, ⟨hs, hx, hp, he⟩, ?_⟩
    rintro s' x' p' ⟨hs', hx', hp', he'⟩
    have eq : (⟨⟨s', hs'⟩, ⟨x', hx'⟩, ⟨p', hp'⟩⟩ : Domain C P S) =
        ⟨⟨s, hs⟩, ⟨x, hx⟩, ⟨p, hp⟩⟩ := hinj (he'.trans he.symm)
    exact ⟨congrArg (fun t => t.1.val) eq, congrArg (fun t => t.2.1.val) eq,
      congrArg (fun t => t.2.2.val) eq⟩

end Schutzenberger
