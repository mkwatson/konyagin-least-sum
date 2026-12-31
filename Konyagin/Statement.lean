/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic

/-!
# A sparse case of Konyagin's least represented sum problem
-/

public section

open scoped Finset Pointwise

namespace Konyagin

/-- For some absolute `c > 0` and all sufficiently large primes `p`, simultaneously for
every integer `2 ≤ d ≤ c log log log log p`, each nonempty set `A` of at most `(log p)^d`
residues has a sum with at most `(2d choose d)` ordered representations in `A × A`.
Logarithms are natural. A pair with equal entries counts once. -/
theorem exists_sum_with_few_representations :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ d : ℕ, 2 ≤ d →
        (d : ℝ) ≤ c * Real.log (Real.log (Real.log (Real.log (p : ℝ)))) →
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ Real.log (p : ℝ) ^ d →
        ∃ t ∈ A + A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} ≤ Nat.centralBinom d := by
  sorry

end Konyagin
