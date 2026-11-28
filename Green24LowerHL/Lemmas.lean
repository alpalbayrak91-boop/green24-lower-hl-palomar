/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Green24LowerHL.Defs

@[expose] public section

open Filter

namespace Green24

namespace variants

/-- From [Aa19] p.577: the trivial upper bound is $n^2$ (non asymptotic). -/
theorem upper_trivial {n : ℕ} : max013AffineTranslates n ≤ n ^ 2 := by
  apply csSup_le
  · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  · rintro k ⟨A, hA, rfl⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product, hA, pow_two]

/-- For `A = {0, ..., 12m - 1}` the pairs `(x, x + d)` with `x < 6m`, `1 ≤ d ≤ 2m` all count. -/
theorem twelve_mul_sq_le (m : ℕ) : 12 * m ^ 2 ≤ max013AffineTranslates (12 * m) := by
  set A : Finset ℤ := (Finset.range (12 * m)).image Int.ofNat with hAdef
  have hA : A.card = 12 * m := by
    rw [hAdef, Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
  have hmem : ∀ z : ℤ, 0 ≤ z → z < 12 * m → z ∈ A := by
    intro z h0 h1
    rw [hAdef, Finset.mem_image]
    exact ⟨z.toNat, Finset.mem_range.2 (by omega), by simp; omega⟩
  have hbdd : BddAbove {k | ∃ A : Finset ℤ, A.card = 12 * m ∧
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card} := by
    refine ⟨(12 * m) ^ 2, ?_⟩
    rintro k ⟨B, hB, rfl⟩
    exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_product, hB, pow_two])
  refine le_trans ?_ (le_csSup hbdd ⟨A, hA, rfl⟩)
  have hS : ((Finset.range (6 * m)) ×ˢ (Finset.Icc 1 (2 * m))).card = 12 * m ^ 2 := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]; ring
  rw [← hS]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.1 : ℤ) + p.2))
  · intro p hp
    have hp' := Finset.mem_coe.1 hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp'
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmem (p.1 : ℤ) (by positivity) (by omega), hmem ((p.1 : ℤ) + p.2) (by positivity) (by omega)⟩, ?_, ?_⟩
    · show (p.1 : ℤ) ≠ (p.1 : ℤ) + p.2
      omega
    · show (p.1 : ℤ) + 3 * (((p.1 : ℤ) + p.2) - p.1) ∈ A
      exact hmem _ (by omega) (by omega)
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega

end variants

end Green24
