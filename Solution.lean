/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Green24LowerHL

@[expose] public section

open Filter

namespace Green24

namespace variants

/-- Asymptotic lower bound (1.2) in [Aa19]. Named after Hardy and Littlewood [HaL28]. -/
theorem lower_HL : gamma ≥ 1/12 := by
  unfold gamma
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (max013AffineTranslates n : ℝ) / ((n : ℝ)^2)) := by
    refine ⟨1, Filter.eventually_map.2 (Filter.Eventually.of_forall fun n => ?_)⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (by positivity)]
      exact_mod_cast upper_trivial
  refine Filter.le_limsup_of_frequently_le ?_ hb
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨12 * (a + 1), by omega, ?_⟩
  have h : ((12 * (a + 1) ^ 2 : ℕ) : ℝ) ≤ (max013AffineTranslates (12 * (a + 1)) : ℝ) := by
    exact_mod_cast twelve_mul_sq_le (a + 1)
  have hpos : (0 : ℝ) < ((12 * (a + 1) : ℕ) : ℝ) ^ 2 := by positivity
  show 1 / 12 ≤ (max013AffineTranslates (12 * (a + 1)) : ℝ) / ((12 * (a + 1) : ℕ) : ℝ) ^ 2
  rw [le_div_iff₀ hpos]
  push_cast at h ⊢
  nlinarith

end variants

end Green24
