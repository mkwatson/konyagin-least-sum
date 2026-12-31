/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Law.Staircase.PointLink
public import Law.Staircase.ManyTables
public import Mathlib.Tactic.Linarith

/-! Exceptional sets for the pointwise counting inequalities. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {W A B C D I : Type} [Fintype W] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] {P Q : W → Prop} {r s : ℝ}

/-- The fraction of records failing a test is at most `r`. -/
def Usual (r : ℝ) (P : W → Prop) : Prop :=
  ∀ T : Finset W, (∀ w ∈ T, ¬P w) → (T.card : ℝ) ≤ r * Fintype.card W

lemma Usual.mono (h : Usual r P) (f : ∀ w, P w → Q w) : Usual r Q := by
  exact fun T hT => h T fun w hw hp => hT w hw (f w hp)

lemma Usual.weaken (h : Usual r P) (hr : r ≤ s) : Usual s P := by
  exact fun T hT => (h T hT).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))

lemma Usual.and (h : Usual r P) (k : Usual s Q) : Usual (r + s) (fun w => P w ∧ Q w) := by
  classical
  intro T hT
  have hp := h (T.filter (fun w => ¬P w)) fun _ hw => (mem_filter.mp hw).2
  have hq := k (T.filter P) fun w hw q =>
    hT w (mem_filter.mp hw).1 ⟨(mem_filter.mp hw).2, q⟩
  rw [add_mul, ← card_filter_add_card_filter_not P, Nat.cast_add, add_comm]
  exact add_le_add hp hq

lemma Usual.all [Fintype I] {p : I → W → Prop} (h : ∀ i, Usual r (p i)) :
    Usual (Fintype.card I * r) (fun w => ∀ i, p i w) := by
  classical
  intro T hT
  let bad (i : I) := T.filter fun w => ¬p i w
  have sub : T ⊆ univ.biUnion bad := by
    intro w hw
    obtain ⟨i, hi⟩ := not_forall.mp (hT w hw)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hw, hi⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => h i _ fun _ hw => (mem_filter.mp hw).2

lemma Usual.tail (f : W → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hs : ∑ w, f w ≤ r * Fintype.card W) (u : ℝ) :
    Usual (r * exp (-u)) (fun w => f w ≤ exp u) := by
  intro T hT
  rw [exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _),
    ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun w hw => (lt_of_not_ge (hT w hw)).le).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)).trans hs)

/-- Logarithm of a fibre's fraction of the full record space. -/
def logFreq (p : W → A) (w : W) := log (vol p w) - log (Fintype.card W)

lemma logFreq_const (w : W) : logFreq (fun _ : W => ()) w = 0 := by
  simp [logFreq, vol, box]

lemma usual_submod (p : W → A) (q : W → B) (r : W → C) (s : W → D)
    (hp : ∀ v w, p v = p w → r v = r w)
    (hq : ∀ v w, q v = q w → r v = r w)
    (hs : ∀ v w, p v = p w → q v = q w → s v = s w) (u : ℝ) :
    Usual (exp (-u)) (fun w =>
      logFreq p w + logFreq q w ≤ logFreq s w + logFreq r w + u) := by
  have H := Usual.tail (r := 1) _ (fun w =>
    div_nonneg (mul_nonneg (vol_pos p w).le (vol_pos q w).le)
      (mul_nonneg (vol_pos s w).le (vol_pos r w).le)) (by
        rw [one_mul]
        exact local_submod p q r s hp hq hs) u
  rw [one_mul] at H
  apply H.mono
  intro w hw
  have hv := (log_le_iff_le_exp (div_pos
    (mul_pos (vol_pos p w) (vol_pos q w)) (mul_pos (vol_pos s w) (vol_pos r w)))).mpr hw
  rw [log_div (mul_pos (vol_pos p w) (vol_pos q w)).ne'
      (mul_pos (vol_pos s w) (vol_pos r w)).ne',
    log_mul (vol_pos p w).ne' (vol_pos q w).ne', log_mul (vol_pos s w).ne' (vol_pos r w).ne'] at hv
  unfold logFreq
  linarith only [hv]

lemma usual_lift (p : W → A) (q : W → B) (n : ℕ)
    (bound : ∀ w, ((box p w).image q).card ≤ n) (u : ℝ) :
    Usual (n * exp (-u)) (fun w => logFreq p w ≤ logFreq q w + u) := by
  have hmean : ∑ w, vol p w / vol q w ≤ (n : ℝ) * Fintype.card W := by
    have eq (w : W) : vol p w / vol q w = ∑ _v ∈ box p w, (vol q w)⁻¹ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]; rfl
    rw [sum_congr rfl (fun w _ => eq w), Point.sum_flip p (fun w _ => (vol q w)⁻¹)]
    rw [mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => (sum_volume q _).trans (Nat.cast_le.mpr (bound w))
  apply (Usual.tail _ (fun w => div_nonneg (vol_pos p w).le (vol_pos q w).le) hmean u).mono
  intro w hw
  have hv := (log_le_iff_le_exp (div_pos (vol_pos p w) (vol_pos q w))).mpr hw
  rw [log_div (vol_pos p w).ne' (vol_pos q w).ne'] at hv
  unfold logFreq
  linarith only [hv]

lemma usual_lower (p : W → A) (m : ℕ) (hm : 0 < m) (a : ℕ)
    (bound : (univ.image p).card ≤ m ^ a) (u : ℝ) :
    Usual (exp (-u)) (fun w => -(a * log m) - u ≤ logFreq p w) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let t := (Fintype.card W : ℝ)
  have hmean : ∑ w, t / vol p w / (m : ℝ) ^ a ≤ 1 * t := by
    rw [← sum_div, one_mul, div_le_iff₀ (by positivity : 0 < (m : ℝ) ^ a)]
    simp_rw [div_eq_mul_inv, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (sum_volume p _).trans (by exact_mod_cast bound)
  have H := Usual.tail _ (fun w => div_nonneg
    (div_nonneg (Nat.cast_nonneg _) (vol_pos p w).le) (by positivity)) hmean u
  rw [one_mul] at H
  apply H.mono
  intro w hw
  have ht : 0 < t := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨w⟩)
  have hv := (log_le_iff_le_exp (div_pos (div_pos ht (vol_pos p w)) (pow_pos hm' a))).mpr hw
  rw [log_div (div_pos ht (vol_pos p w)).ne' (pow_pos hm' a).ne',
    log_div ht.ne' (vol_pos p w).ne', log_pow] at hv
  change _ ≤ log (vol p w) - log t
  linarith only [hv]

lemma usual_density [DecidableEq W] (p : W → A) (S : Finset W) (L : ℝ) (hL : 0 < L) :
    Usual L⁻¹ (fun w => w ∈ S → vol p w ≤ L * (S ∩ box p w).card) := by
  intro T hT
  have ht (w) (hw : w ∈ T) := not_imp.mp (hT w hw)
  have sub : T ⊆ S := fun w hw => (ht w hw).1
  rw [inv_mul_eq_div, le_div_iff₀ hL, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg sub ?_).trans (density_cost p S))
  · intro w hw
    have hc : 0 < ((S ∩ box p w).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨w, mem_inter.mpr ⟨sub hw, by simp⟩⟩)
    exact (le_div_iff₀ hc).mpr (lt_of_not_ge (ht w hw).2).le
  · exact fun w _ _ => div_nonneg (vol_pos p w).le (Nat.cast_nonneg _)

end
end Konyagin
