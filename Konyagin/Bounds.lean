/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Iteration

/-! A polynomial bound in the slack for the elementary cover. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {d k i : ℕ}

lemma gap_bound {L : ℝ} (hL : 1 ≤ L) (d : ℕ) :
    (1 - (1 - 1 / L / 2) ^ (1 / ((d : ℝ) + 1)))⁻¹ ≤ 2 * L * ((d : ℝ) + 1) := by
  let q := 1 - 1 / L / 2
  let x := q ^ (1 / ((d : ℝ) + 1))
  have hl := zero_lt_one.trans_le hL
  have hq : 0 < q := by
    have he : 1 / L ≤ 1 := (div_le_iff₀ hl).mpr (by simpa)
    unfold q
    linarith
  have hx : 0 ≤ x := rpow_nonneg hq.le _
  have pow : x ^ (d + 1) = q := by
    unfold x
    rw [one_div, ← Nat.cast_succ]
    exact rpow_inv_natCast_pow hq.le (by omega)
  have h := one_add_mul_le_pow (a := x - 1) (by linarith) (d + 1)
  rw [show 1 + (x - 1) = x by ring, pow, Nat.cast_succ] at h
  apply inv_le_of_inv_le₀ (by positivity)
  rw [← one_div, div_le_iff₀ (by positivity), mul_assoc]
  change 1 ≤ (1 - x) * (2 * (L * ((d : ℝ) + 1)))
  have h' : 1 / L / 2 ≤ ((d : ℝ) + 1) * (1 - x) := by unfold q at h; linarith
  have he := mul_le_mul_of_nonneg_left h' hl.le
  rw [← mul_div_assoc, mul_one_div_cancel hl.ne'] at he
  linarith

lemma coverFactor_le (hi : 1000 ≤ i) : coverFactor i ≤ slack i ^ 14 := by
  let s := slack i
  have hs : (i : ℝ) + 2 ≤ s := slack_ge i
  have hi' : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 1 ≤ s := by linarith
  have hpow : (2 : ℝ) ^ i ≤ s :=
    (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg i)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ i))
  have h4 : 4 * (i : ℝ) + 6 ≤ s * s :=
    (show 4 * (i : ℝ) + 6 ≤ 4 * s by linarith).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hC : linkCost i ≤ s ^ 6 := by
    unfold linkCost
    calc
      _ ≤ s * s * (s * (s * s) * s) := by
        have h2 : (2 : ℝ) ≤ s := by linarith
        have h3 : (i : ℝ) ≤ s := by linarith
        have h5 : (1000 : ℝ) ≤ s := by linarith
        gcongr
      _ = _ := by ring
  have hD : (2 * s ^ 2 + 1) * 4 ≤ s ^ 12 := by
    have h := one_le_pow₀ h1 (n := 2)
    have h' := mul_le_mul_of_nonneg_right (show 12 ≤ s by linarith) (sq_nonneg s)
    refine le_trans ?_ (pow_le_pow_right₀ h1 (show 3 ≤ 12 by decide))
    nlinarith only [h, h']
  refine (add_le_add (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ s ^ 6)) hD).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ h1 (show 13 ≤ 14 by decide))
  nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ s by linarith)
    (show 0 ≤ s ^ 12 by positivity)]

lemma iterationFactor_le (hi : 1000 ≤ i) (hd : d + 1 ≤ i) :
    iterationFactor 10 (5 * i + 6) (coverFactor i) (1 / slack i ^ 6)
      (1 / ((d : ℝ) + 1)) ≤ slack i ^ 40 := by
  let s := slack i
  have hs : (i : ℝ) + 2 ≤ s := slack_ge i
  have hi' : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have hd' : (d : ℝ) + 1 ≤ i := by exact_mod_cast hd
  have h1 : 1 ≤ s := by linarith
  have hp : 0 < s := by linarith
  have hK : 2 * (((5 * i + 6 : ℕ) : ℝ) + 3) / (1 / s ^ 6) + (10 : ℕ) + 3 ≤ s ^ 10 := by
    push_cast
    rw [one_div, div_inv_eq_mul]
    have h6 := one_le_pow₀ h1 (n := 6)
    calc
      _ ≤ 20 * s * s ^ 6 := by
        linarith only [h6, mul_le_mul_of_nonneg_right
          (show 2 * (5 * (i : ℝ) + 6 + 3) + 13 ≤ 20 * s by linarith)
          (by positivity : 0 ≤ s ^ 6)]
      _ ≤ s * s * s ^ 6 := by gcongr; linarith
      _ ≤ s ^ 10 := (show s * s * s ^ 6 = s ^ 8 by ring).trans_le
        (pow_le_pow_right₀ h1 (by decide))
  have hg := gap_bound (one_le_pow₀ h1 (n := 6)) d
  have hg' := hg.trans (show 2 * s ^ 6 * ((d : ℝ) + 1) ≤ s ^ 8 by
    calc
      _ ≤ s * s ^ 6 * s := by gcongr <;> linarith
      _ = _ := by ring)
  have hC : 0 ≤ coverFactor i := by unfold coverFactor linkCost; positivity
  have hq : 1 - 1 / s ^ 6 / 2 < 1 := sub_lt_self _ (by positivity)
  have hq0 : 0 ≤ 1 - 1 / s ^ 6 / 2 := by
    have h : 1 / s ^ 6 ≤ 1 := (div_le_iff₀ (by positivity : 0 < s ^ 6)).mpr
      (by simpa using one_le_pow₀ h1 (n := 6))
    linarith
  have hgap := sub_nonneg.mpr (rpow_le_one hq0 hq.le
    (by positivity : 0 ≤ 1 / ((d : ℝ) + 1)))
  unfold iterationFactor
  rw [div_eq_mul_inv]
  have h := mul_le_mul (mul_le_mul hK (coverFactor_le hi) hC (by positivity))
    hg' (inv_nonneg.mpr hgap) (by positivity)
  refine (add_le_add h le_rfl).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ h1 (show 33 ≤ 40 by decide))
  nlinarith only [one_le_pow₀ h1 (n := 32), mul_le_mul_of_nonneg_right
    (show 2 ≤ s by linarith) (show 0 ≤ s ^ 32 by positivity)]

lemma quota_bounds (hd : 2 ≤ d) :
    2 ≤ blocks d 2 + 1 ∧ blocks d 2 + 1 ≤ 4 ^ d ∧
      ∀ l, 0 < l → l ≤ d → blocks l 2 < blocks d 2 + 1 := by
  have e := blocks_pair d (by omega)
  have p := blocks_pos (show 0 < d by omega) 2
  have h := Nat.centralBinom_le_four_pow d
  refine ⟨by omega, by omega, ?_⟩
  intro l hl le
  have := Nat.centralBinom_strictMono.monotone le
  have := blocks_pair l hl
  omega

lemma index_lower (d k : ℕ) :
    1000 ≤ linkIndex d k ∧ d + 1 ≤ linkIndex d k := by
  have a : 1000 ≤ toll (depth d) k := by
    unfold toll
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    have h : 100 ≤ reserve (depth d) k := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have b : d + 1 ≤ levels d :=
    le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨by have := (index_large d k).2; omega,
    b.trans (Nat.le_mul_of_pos_right _ (by unfold toll reserve; positivity))⟩

lemma depth_bound (hd : 2 ≤ d) : (depth d : ℝ) ≤ exp (40 * d) := by
  let A := exp (8 * (d : ℝ))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 8 * (d : ℝ) + 1 ≤ A := add_one_le_exp _
  have h1 : 1 ≤ A := by linarith
  have h4 : (4 : ℝ) ^ d ≤ A := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    linarith only [mul_le_mul_of_nonneg_left (log_le_self
      (show (0 : ℝ) ≤ 4 by norm_num)) (Nat.cast_nonneg (α := ℝ) d), hd']
  have hl : (levels d : ℝ) ≤ A ^ 3 := by
    unfold levels
    push_cast
    have h16 : 16 ≤ A := by linarith
    have hD : (d : ℝ) + 1 ≤ A := by linarith
    rw [show A ^ 3 = A * A * A by ring]
    gcongr
  have h3 : (levels d : ℝ) + 2 ≤ A ^ 4 := by
    nlinarith only [hl, one_le_pow₀ h1 (n := 3), mul_le_mul_of_nonneg_right
      (show 3 ≤ A by linarith) (show 0 ≤ A ^ 3 by positivity)]
  have he : (depth d : ℝ) = ((levels d : ℝ) + 2) * (d + 1 : ℝ) := by
    unfold depth
    push_cast
    ring
  rw [he]
  refine (mul_le_mul h3 (show (d : ℝ) + 1 ≤ A by linarith)
    (by positivity) (by positivity)).trans ?_
  unfold A
  rw [← pow_succ, ← exp_nat_mul]
  exact le_of_eq (congrArg exp (by push_cast; ring))

lemma index_upper (hd : 2 ≤ d) (hk : k ≤ 4 ^ d) :
    (linkIndex d k : ℝ) + 2 ≤ exp (40 * depth d) := by
  let n := depth d
  let A := exp (4 * (n : ℝ))
  have hp : 100 ≤ levels d := by
    unfold levels
    calc
      100 ≤ 16 * (2 + 1) * 4 ^ 2 := by decide
      _ ≤ _ := by gcongr
  have hln : levels d ≤ n := by
    have h := Nat.le_mul_of_pos_right (levels d + 1) (show 0 < d + 1 by omega)
    unfold n depth
    omega
  have hnd : d ≤ n := by unfold n depth; omega
  have hn : (100 : ℝ) ≤ n := by exact_mod_cast hp.trans hln
  have ha : 4 * (n : ℝ) + 1 ≤ A := add_one_le_exp _
  have h1 : 1 ≤ A := by linarith
  have h4 : (4 : ℝ) ^ n ≤ A := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (log_le_self (by norm_num)) (Nat.cast_nonneg _)
  have h2 : (2 : ℝ) ^ n ≤ A := (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans h4
  have hk' : (k : ℝ) ≤ A := by
    exact le_trans (by exact_mod_cast hk.trans (Nat.pow_le_pow_right
      (by decide : 0 < 4) hnd) : (k : ℝ) ≤ 4 ^ n) h4
  have hr : (reserve n k : ℝ) ≤ A ^ 3 := by
    have hs : (2 : ℝ) ^ n + k + n + 10 ≤ A * A := by
      nlinarith only [h2, hk', ha, hn, mul_le_mul_of_nonneg_right
        (show 4 ≤ A by linarith) (show 0 ≤ A by linarith)]
    unfold reserve
    push_cast
    exact (mul_le_mul (show 100 ≤ A by linarith) hs (by positivity) (by linarith)).trans_eq
      (by ring)
  have ht : (toll n k : ℝ) ≤ A ^ 5 := by
    unfold toll
    push_cast
    rw [show A ^ 5 =  A * A ^ 3 * A by ring]
    have h10 : 10 ≤ A := by linarith
    gcongr
  have hi : (linkIndex d k : ℝ) ≤ A ^ 7 := by
    change ((levels d * (4 ^ n * toll n k) : ℕ) : ℝ) ≤ _
    push_cast
    have hl : (levels d : ℝ) ≤ A := (Nat.cast_le.mpr hln).trans (by linarith)
    rw [show A ^ 7 = A * (A * A ^ 5) by ring]
    gcongr
  have hu : (linkIndex d k : ℝ) + 2 ≤ A ^ 8 := by
    nlinarith only [hi, one_le_pow₀ h1 (n := 7), mul_le_mul_of_nonneg_right
      (show 3 ≤ A by linarith) (show 0 ≤ A ^ 7 by positivity)]
  refine hu.trans ?_
  change exp (4 * (n : ℝ)) ^ 8 ≤ exp (40 * n)
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith

lemma range_bound {Y : ℝ} (hd : 2 ≤ d) (hk : k ≤ 4 ^ d) (hY : 2 ≤ Y)
    (h : (d : ℝ) ≤ 1 / 1000 * log (log Y)) :
    (100 * ((linkIndex d k : ℝ) + 2) ^ 3) ^ 2 ≤ Y := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hY' : 0 < Y := by linarith
  have hl : 0 < log Y := log_pos (by linarith)
  have h₁ : 1000 * (d : ℝ) ≤ log (log Y) := by linarith
  have h₂ : 440 * exp (40 * (d : ℝ)) ≤ log Y := by
    have hm : 440 ≤ exp (960 * (d : ℝ)) := by
      linarith only [add_one_le_exp (960 * (d : ℝ)), hd']
    refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact (le_log_iff_exp_le hl).mp (by linarith only [h₁])
  have h₃ : log ((linkIndex d k : ℝ) + 2) ≤ 40 * depth d :=
    (log_le_iff_le_exp (by positivity)).mpr (index_upper hd hk)
  apply (log_le_log_iff (by positivity) hY').mp
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith only [h₂, h₃, depth_bound hd, log_le_self (show (0 : ℝ) ≤ 100 by norm_num),
    one_le_exp (show 0 ≤ 40 * (d : ℝ) by positivity)]

end
end Konyagin
