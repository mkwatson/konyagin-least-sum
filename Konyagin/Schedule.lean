/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Progress
public import Law.Staircase.PointLocal

/-! Budgets for the finite descent. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

/-- Number of steps of size δ in a unit of log alphabet size. -/
def levels (d : ℕ) := 16 * (d + 1) * 4 ^ d

/-- Strict upper bound for the initial cost. -/
def depth (d : ℕ) := (levels d + 1) * (d + 1) + d + 1

/-- An upper bound for the logarithm of the number of tests at any stage. -/
def reserve (n k : ℕ) := 100 * (2 ^ n + k + n + 10)

/-- Logarithmic loss allowed in a single exceptional-set estimate. -/
def toll (n k : ℕ) := 10 * reserve n k * 4 ^ n

/-- One index for the entire family of frames at this quota. -/
def linkIndex (d k : ℕ) := levels d * (4 ^ depth d * toll (depth d) k)

/-- Minus the logarithm of the probability guaranteed at depth `r`. -/
def debit (n k r : ℕ) : ℝ := reserve n k * (4 : ℝ) ^ r

/-- Accumulated error in the location of a maximizer. -/
def drift (n k r : ℕ) : ℝ := ((2 : ℝ) ^ r - 1) * toll n k

variable {p n k d r i : ℕ}

lemma test_counts (hp : p ≤ 2 ^ n) :
    (checks p k : ℝ) ≤ exp (reserve n k) ∧
      (choices p k n : ℝ) ≤ exp (reserve n k) := by
  let R := (2 : ℝ) ^ n + k + n + 10
  let A := exp (2 * R)
  have hp' : (p : ℝ) ≤ 2 ^ n := by exact_mod_cast hp
  have hR : 10 ≤ R := by unfold R; exact le_add_of_nonneg_left (by positivity)
  have ha : 2 * R ≤ A := by unfold A; linarith [add_one_le_exp (2 * R)]
  have h1 : 1 ≤ A := by linarith
  have hk : (k : ℝ) * 2 ≤ A := by
    unfold R at ha
    linarith [Nat.cast_nonneg (α := ℝ) n, pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have hn : (n : ℝ) + 1 ≤ A := by
    unfold R at ha
    linarith [Nat.cast_nonneg (α := ℝ) k, pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have ht : (2 : ℝ) ^ (p + p) ≤ A := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow, Nat.cast_add]
    have hl := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    unfold R
    linarith [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (p : ℝ) + p by positivity), Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) k]
  have hb : A ^ 6 ≤ exp (reserve n k) := by
    unfold A reserve
    rw [← exp_nat_mul, exp_le_exp]
    push_cast
    change 6 * (2 * R) ≤ 100 * R
    linarith
  simp only [checks, Packet.tests, choices, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  have h10 : (10 : ℝ) ≤ A := by linarith
  have h4 : (4 : ℝ) ≤ A := by linarith
  constructor
  · refine le_trans ?_ hb
    calc
      _ ≤ A * (A * (A * (A * A))) + A * (A * (A * A)) := by gcongr
      _ ≤ A ^ 6 := by
        nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ A by linarith)
          (show 0 ≤ A ^ 5 by positivity), pow_le_pow_right₀ h1 (show 4 ≤ 5 by decide)]
  · exact le_trans (show _ ≤ A * (A * A) by gcongr)
      ((show A * (A * A) = A ^ 3 by ring).trans_le
        ((pow_le_pow_right₀ h1 (show 3 ≤ 6 by decide)).trans hb))

lemma debit_bounds (h : r ≤ n) :
    2 ≤ debit n k r ∧ (reserve n k : ℝ) ≤ debit n k r ∧
      4 * debit n k r ≤ toll n k := by
  have hR : (2 : ℝ) ≤ reserve n k := by
    exact_mod_cast (show 2 ≤ reserve n k by
      unfold reserve
      exact le_trans (by decide : 2 ≤ 100) (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₁ : (reserve n k : ℝ) ≤ debit n k r :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  refine ⟨hR.trans h₁, h₁, ?_⟩
  unfold toll debit
  push_cast
  rw [← mul_assoc]
  gcongr
  · norm_num
  · norm_num

lemma mass_budget (hp : p ≤ 2 ^ n) (h : r < n) :
    checks p k * exp (-(toll n k : ℝ)) + choices p k n * exp (-debit n k (r + 1)) <
      exp (-debit n k r) * exp (-debit n k r) := by
  obtain ⟨h₁, h₂, h₃⟩ := debit_bounds (k := k) h.le
  have he : debit n k (r + 1) = 4 * debit n k r := by unfold debit; rw [pow_succ]; ring
  rw [he, ← exp_add]
  obtain ⟨ha, hb⟩ := test_counts (k := k) hp
  let x := debit n k r
  have a : checks p k * exp (-(toll n k : ℝ)) ≤ exp (-(3 * x)) := by
    refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    unfold x
    linarith
  have b : choices p k n * exp (-(4 * x)) ≤ exp (-(3 * x)) := by
    refine (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    unfold x
    linarith
  refine (add_le_add a b).trans_lt ?_
  have hx : 2 < exp x := by linarith only [add_one_le_exp x, show 2 ≤ x from h₁]
  rw [← two_mul]
  apply (mul_lt_mul_of_pos_right hx (exp_pos _)).trans_le
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by unfold x; ring))

lemma drift_step (n k r : ℕ) :
    2 * drift n k r + toll n k = drift n k (r + 1) := by
  unfold drift
  rw [pow_succ]
  ring

lemma drift_le (h : r ≤ n) :
    0 ≤ drift n k r ∧ drift n k r ≤ (4 : ℝ) ^ n * toll n k := by
  have h1 := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := r)
  have h4 : (2 : ℝ) ^ r ≤ 4 ^ n :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) r).trans
    (pow_le_pow_right₀ (by norm_num) h)
  exact ⟨mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)⟩

lemma toll_covers (hp : p ≤ 2 ^ n) :
    2 * (p : ℝ) * log 4 ≤ toll n k := by
  have h : 2 * (p : ℝ) * 4 ≤ reserve n k := by
    exact_mod_cast (show 2 * p * 4 ≤ reserve n k by unfold reserve; omega)
  have h' := debit_bounds (k := k) (Nat.zero_le n)
  have hl := mul_le_mul_of_nonneg_left (log_le_self (show (0 : ℝ) ≤ 4 by norm_num))
    (show 0 ≤ 2 * (p : ℝ) by positivity)
  linarith only [hl, h, h'.1, h'.2.1, h'.2.2]

lemma index_large (d k : ℕ) :
    4 * 2 ^ depth d + 3 ≤ linkIndex d k ∧
      2 * toll (depth d) k ≤ linkIndex d k := by
  have hl : 16 ≤ levels d :=
    le_trans (by omega : 16 ≤ 16 * (d + 1))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hu : 4 * 2 ^ depth d + 3 ≤ toll (depth d) k := by
    unfold toll
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    unfold reserve
    omega
  have hi : 2 * toll (depth d) k ≤ linkIndex d k := by
    unfold linkIndex
    exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  exact ⟨by omega, hi⟩

lemma slack_log (hi : 2 ≤ i) : (i : ℝ) ≤ log (slack i) := by
  have h₁ : 1 ≤ log ((i : ℝ) + 2) := by
    refine (log_two_mul (by decide : 2 ≤ 2)).trans (log_le_log (by norm_num) ?_)
    have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    linarith
  rw [slack, log_pow, Nat.cast_succ]
  exact le_trans (by linarith : (i : ℝ) ≤ i + 1) (le_mul_of_one_le_right (by positivity) h₁)

lemma radius_fits {m : ℕ} (hm : 4 ≤ m) (hi : 4 * p + 3 ≤ i) :
    4 * p * m ^ 3 ≤ m ^ i := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < m) hi)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := 4 * p)).le.trans
    (Nat.pow_le_pow_left (by omega) _))

end
end Konyagin
