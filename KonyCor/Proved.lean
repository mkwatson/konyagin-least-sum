/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyCor.Statement
import Konyagin.Endgame

/-! # A power saving and a lower bound for the representation threshold -/

public section

open Finset Real Filter
open scoped Pointwise

namespace KonyCor
namespace Proved

/-- The floor is eventually admissible, and even the crude bound `4^D`
is strictly smaller than `log p`. -/
private lemma eventually_sparse_range :
    ∀ᶠ p : ℕ in atTop, 16 ≤ log p ∧ 2 ≤ log (log p) ∧ 2 ≤ sparseDegree p ∧
      (sparseDegree p : ℝ) ≤ 1 / 1000 * log (log (log (log p))) ∧
      (4 : ℝ) ^ sparseDegree p < log p := by
  have hX := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hY := tendsto_log_atTop.comp hX
  have hW := tendsto_log_atTop.comp (tendsto_log_atTop.comp hY)
  filter_upwards [hX.eventually_ge_atTop 16, hY.eventually_ge_atTop 2,
    hW.eventually_ge_atTop 2000] with p hx hy hw
  change 16 ≤ log p at hx
  change 2 ≤ log (log p) at hy
  change 2000 ≤ log (log (log (log p))) at hw
  have hD : (sparseDegree p : ℝ) ≤ 1 / 1000 * log (log (log (log p))) := by
    rw [one_div, inv_mul_eq_div]
    exact Nat.floor_le (by linarith)
  refine ⟨hx, hy, Nat.le_floor ?_, hD, ?_⟩
  · push_cast
    linarith
  apply (log_lt_log_iff (by positivity) (by linarith)).mp
  rw [log_pow]
  have hlog := log_le_self (log_nonneg (show 1 ≤ log (log p) by linarith))
  have hfour := mul_le_mul_of_nonneg_left (log_le_self (show (0 : ℝ) ≤ 4 by norm_num))
    (Nat.cast_nonneg (sparseDegree p))
  linarith [log_le_self (show 0 ≤ log (log p) by linarith)]

/-- Descend while the preceding degree still covers the set. When descent
stops above two, `X ^ k < n` gives `4 ^ k ≤ √n` for the preceding degree `k`. -/
private lemma exists_covering_degree {X n : ℝ} {D : ℕ} (hX : 16 ≤ X) (hn : 1 ≤ n)
    (hD : 2 ≤ D) (hsize : n ≤ X ^ D) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ D ∧ n ≤ X ^ d ∧ (4 : ℝ) ^ d ≤ 16 * √n := by
  induction D, hD using Nat.le_induction with
  | base =>
    refine ⟨2, le_rfl, le_rfl, hsize, ?_⟩
    nlinarith [one_le_sqrt.mpr hn]
  | succ k hk ih =>
    rcases le_or_gt n (X ^ k) with h | h
    · obtain ⟨d, hd, hdk, hs, hb⟩ := ih h
      exact ⟨d, hd, hdk.trans k.le_succ, hs, hb⟩
    refine ⟨k + 1, hk.trans k.le_succ, le_rfl, hsize, ?_⟩
    have hroot : (4 : ℝ) ^ k ≤ √n := by
      apply le_sqrt_of_sq_le
      rw [pow_right_comm]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num; exact hX) k).trans h.le
    rw [pow_succ, mul_comm]
    exact mul_le_mul (by norm_num) hroot (by positivity) (by norm_num)

/-- The power-saving remark of Section 1. -/
theorem exists_sum_with_sqrt_bound :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      2 ≤ sparseDegree p ∧
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ log p ^ sparseDegree p →
        ∃ t ∈ A + A, (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} : ℝ) ≤ 16 * √(A.card : ℝ) := by
  obtain ⟨p₀, h₀⟩ := eventually_atTop.mp eventually_sparse_range
  refine ⟨p₀, fun p hp hlarge => ?_⟩
  obtain ⟨hx, hy, hD, hupper, -⟩ := h₀ p hlarge
  refine ⟨hD, fun A ha hsize => ?_⟩
  have hn : 1 ≤ (A.card : ℝ) := by exact_mod_cast ha.card_pos
  obtain ⟨d, hd, hdD, hs, hb⟩ := exists_covering_degree hx hn hD hsize
  have hu := (Nat.cast_le.mpr hdD).trans hupper
  obtain ⟨t, ht, hr⟩ := Konyagin.few_explicit hp hy hd hu A ha hs
  refine ⟨t, ht, le_trans ?_ hb⟩
  exact_mod_cast hr.trans (Nat.centralBinom_le_four_pow d)

/-- The lower bound (1) in its universal form. -/
theorem exists_sum_below_log_ceiling :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      2 ≤ sparseDegree p ∧
      ∀ A : Finset (ZMod p), A.Nonempty → (A.card : ℝ) ≤ log p ^ sparseDegree p →
        ∃ t ∈ A + A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} < ⌈log (p : ℝ)⌉₊ := by
  obtain ⟨p₀, h₀⟩ := eventually_atTop.mp eventually_sparse_range
  refine ⟨p₀, fun p hp hlarge => ?_⟩
  obtain ⟨-, hy, hD, hupper, hpow⟩ := h₀ p hlarge
  refine ⟨hD, fun A ha hsize => ?_⟩
  obtain ⟨t, ht, hr⟩ := Konyagin.few_explicit hp hy hD hupper A ha hsize
  refine ⟨t, ht, Nat.lt_ceil.mpr (lt_of_le_of_lt ?_ hpow)⟩
  exact_mod_cast hr.trans (Nat.centralBinom_le_four_pow _)

end Proved

example : (type_of% Proved.exists_sum_with_sqrt_bound) = SqrtBound := rfl
example : (type_of% Proved.exists_sum_below_log_ceiling) = LogCeilingBound := rfl

end KonyCor
