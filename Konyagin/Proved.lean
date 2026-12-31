/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Endgame
import Konyagin.Statement

/-! A uniform sparse case of Konyagin's least represented sum problem. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

namespace Proved

/-- A single choice of the constant and threshold works throughout the stated range. -/
theorem exists_sum_with_few_representations :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ d : ℕ, 2 ≤ d →
        (d : ℝ) ≤ c * Real.log (Real.log (Real.log (Real.log (p : ℝ)))) →
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ Real.log (p : ℝ) ^ d →
        ∃ t ∈ A + A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} ≤ Nat.centralBinom d := by
  have hlog := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨p₀, h₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_log_atTop.comp hlog).eventually_ge_atTop 2)
  refine ⟨1 / 1000, by norm_num, p₀, ?_⟩
  exact fun p hp hlarge d hd h => few_explicit hp (h₀ p hlarge) hd h

end Proved

-- The theorem has the reviewed type by definitional equality.
example : Proved.exists_sum_with_few_representations =
    Konyagin.exists_sum_with_few_representations := rfl

end
end Konyagin
