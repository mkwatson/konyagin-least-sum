/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Two consequences of the sparse bound for the least represented sum -/

@[expose] public section

open scoped Finset Pointwise
open Real

namespace KonyCor

/-- The integer degree in Section 1, with natural logarithms. -/
noncomputable def sparseDegree (p : ℕ) : ℕ :=
  ⌊log (log (log (log (p : ℝ)))) / 1000⌋₊

/-- Throughout the sparse range some attained sum has at most
`16 √|A|` ordered representations. -/
def SqrtBound : Prop :=
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      2 ≤ sparseDegree p ∧
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ log p ^ sparseDegree p →
        ∃ t ∈ A + A, (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} : ℝ) ≤ 16 * √(A.card : ℝ)

/-- The universal form of (1). The ordered count is strictly below `⌈log p⌉`. -/
def LogCeilingBound : Prop :=
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      2 ≤ sparseDegree p ∧
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ log p ^ sparseDegree p →
        ∃ t ∈ A + A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} < ⌈log (p : ℝ)⌉₊

end KonyCor
