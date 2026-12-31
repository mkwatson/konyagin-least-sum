/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Schedule

/-! Uniform finite link selection. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

/-- The conclusion of the link lemma at a specified common index. -/
def LinksAt (d k i : ℕ) : Prop :=
  ∀ T : Frame, law 2 k T.G T.n T.R T.E → (i + 2) ^ (i + 1) ≤ T.R.card →
    ∃ r c, r ≤ i ∧ c ≤ i ∧ (T.R.card : ℝ) / slack i ^ 6 ≤
      (UniformLinkedLabels T.R T.E T.n r c (slope (1 / ((d : ℝ) + 1)) T.R.card i)).card

variable {T : Frame} {k d n i : ℕ} {b δ L α : ℝ}

lemma no_descent (D : Rows 2 k T.R T.E (T.n ^ 3))
    (hd : 2 ≤ d) (hn : n = depth d)
    (hδ : 0 < δ) (hb : 16 * (4 : ℝ) ^ d * δ ≤ b)
    (hm : log T.R.card ≤ (d + 1 : ℝ) * b)
    (hx : b ≤ log T.R.card) (hj : log T.R.card ≤ (levels d : ℝ) * δ)
    (hu : (4 : ℝ) ^ n * toll n k ≤ δ)
    (hL : 1 ≤ L) (huL : 2 * (toll n k : ℝ) ≤ log L)
    (heL : (4 : ℝ) ^ n * toll n k ≤ log L)
    (hk : 2 ≤ k) (hq : ∀ l, 0 < l → l ≤ d → blocks l 2 < k)
    (hi : 4 * 2 ^ n + 3 ≤ i)
    (fit : L ^ 6 * exp b ≤ linkScale T.R α)
    (few : ∀ r ≤ i, ((UniformLinkedLabels T.R T.E T.n r i α).card : ℝ) <
      T.R.card / L ^ 6) : False := by
  classical
  have hu0 : 0 ≤ (toll n k : ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  let Good (m : ℕ) := ∃ (r j : ℕ) (P : Packet T) (B : Finset P.I) (V : Finset P.W),
    Fintype.card P.I = 2 ^ r ∧ B.card ≤ d ∧ j * (d + 1) + B.card = m ∧ r + m < n ∧
    exp (-debit n k r) * Fintype.card P.W ≤ V.card ∧
    ∀ w ∈ V, NearPeak d j δ (drift n k r) (P.value b w) B
  have initial : ∃ m, Good m := by
    have hsize : Fintype.card (Packet.start T).I = 1 := Fintype.card_unit
    refine ⟨(levels d + 1) * (d + 1) + 1, 0, levels d + 1, Packet.start T, univ, univ,
      hsize.trans (pow_zero _).symm, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [card_univ, hsize] using (show 1 ≤ d by omega)
    · rw [card_univ, hsize]
    · rw [hn, depth]
      omega
    · rw [card_univ]
      apply mul_le_of_le_one_left (Nat.cast_nonneg _)
      exact exp_le_one_iff.mpr (by linarith only [(debit_bounds (k := k) (Nat.zero_le n)).1])
    · intro w _
      exact start_peak b δ _ _ _ T hb0 hx (drift_le (Nat.zero_le n)).1 hδ.le
        (by simpa using hj) w
  obtain ⟨r, j, P, B, V, hp, hB, em, hr, hv, peaks⟩ := Nat.find_spec initial
  have hr' : r < n := by omega
  have sz : Fintype.card P.I ≤ 2 ^ n := hp.trans_le (Nat.pow_le_pow_right (by decide) hr'.le)
  have hs : 4 * Fintype.card P.I + 3 ≤ i := by omega
  have he := (drift_le (k := k) hr').2
  rw [← drift_step] at he
  have step := P.usual_decrease D (j := j) B hB hδ hb hm (toll_covers sz) hu0
    (drift_le hr'.le).1 (he.trans hu) hL huL (he.trans heL) hk hq
    (radius_fits T.size hs) fit (fun t ht => few t (by omega))
  obtain ⟨a, j', S, early, U, prob, nextPeak⟩ :=
    P.extract_decrease D B V (exp_pos _).le hv (exp_pos _).le peaks
      (show j * (d + 1) + B.card ≤ n by omega) step (mass_budget sz hr')
  have lt : j' * (d + 1) + S.card < Nat.find initial := early.2.trans_eq em
  apply Nat.find_min initial lt
  refine ⟨r + 1, j', P.double D a, S, U, ?_, early.1, rfl, by omega, prob, ?_⟩
  · change Fintype.card (P.I ⊕ P.I) = _
    rw [Fintype.card_sum, hp, pow_succ, mul_two]
  · rw [← drift_step]
    exact nextPeak

/-- The link index works for every table of the indicated quota. -/
theorem quantitative_dense_links (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hq : ∀ l, 0 < l → l ≤ d → blocks l 2 < k) :
    LinksAt d k (linkIndex d k) := by
  intro T law large
  let n := depth d
  let i := linkIndex d k
  have hi : 4 * 2 ^ n + 3 ≤ i := (index_large d k).1
  have hi2 : 2 ≤ i := by omega
  have hm : 2 ≤ T.R.card := hi2.trans ((Nat.le_add_right i 2).trans
    ((Nat.le_self_pow (by omega : i + 1 ≠ 0) _).trans large))
  have hL : slack i ≤ T.R.card := by
    unfold slack
    exact_mod_cast large
  let M := log T.R.card
  let b := M * (1 / ((d : ℝ) + 1))
  let δ := M / levels d
  have hM : 0 < M := log_pos (by exact_mod_cast (show 1 < T.R.card by omega))
  have hl : (0 : ℝ) < levels d := by unfold levels; positivity
  have hδ : 0 < δ := div_pos hM hl
  have hj : M = levels d * δ := (mul_div_cancel₀ M hl.ne').symm
  have he : (4 : ℝ) ^ n * toll n k ≤ log (slack i) := by
    refine le_trans ?_ (slack_log hi2)
    have h : 1 ≤ levels d := Nat.one_le_of_lt (Nat.cast_pos (α := ℝ) |>.mp hl)
    change _ ≤ ((levels d * (4 ^ n * toll n k) : ℕ) : ℝ)
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h)
  have hu : (4 : ℝ) ^ n * toll n k ≤ δ := by
    apply (le_div_iff₀ hl).mpr
    rw [mul_comm]
    have h : (i : ℝ) ≤ M := (slack_log hi2).trans (log_le_log (slack_pos _) hL)
    unfold i linkIndex at h
    push_cast at h
    exact h
  have hb : 16 * (4 : ℝ) ^ d * δ ≤ b := by
    unfold b δ levels
    push_cast
    exact le_of_eq (by field_simp)
  have hmb : M = ((d : ℝ) + 1) * b := by unfold b; field_simp
  have hx : b ≤ M := by
    exact mul_le_of_le_one_right hM.le (one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1) (by simp) |>.trans (by norm_num))
  have huL : 2 * (toll n k : ℝ) ≤ log (slack i) :=
    le_trans (by exact_mod_cast (index_large d k).2 : 2 * (toll n k : ℝ) ≤ i) (slack_log hi2)
  let α := slope (1 / ((d : ℝ) + 1)) T.R.card i
  have fit : slack i ^ 6 * exp b ≤ linkScale T.R α := by
    apply le_trans _ (Nat.le_ceil _)
    unfold α
    rw [slope_eq _ hm, Real.rpow_def_of_pos (Nat.cast_pos.mpr T.labels_pos)]
  by_contra! few
  exact no_descent (T := T) (Classical.choice law) hd rfl hδ hb hmb.le hx hj.le hu
    (slack_one i) huL he hk hq hi fit (fun r hr => few r i hr le_rfl)

end
end Konyagin
