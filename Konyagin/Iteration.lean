/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Dense
public import Law.Staircase.LongBall

/-! A version of the elementary iteration retaining its constants.

The proofs of `dense_of_links` and `iterate_explicit` adapt
`Point.dense_for` and `Point.iterate_dense` in the coincidence law (49c1313). -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

/-- Coefficient in the local cover including the small alphabet case. -/
def coverFactor (i : ℕ) :=
  linkCost i * slack i ^ 6 + (2 * (slack i) ^ 2 + 1) * 4

/-- Coefficient after summing the costs of successive smaller alphabets. -/
def iterationFactor (j c : ℕ) (C η α : ℝ) :=
  (2 * ((c : ℝ) + 3) / η + (j : ℝ) + 3) * C / (1 - (1 - η / 2) ^ α) + 1

/-- A covering guarantee at one specified set of constants. -/
def DenseAt (law : TableLaw) (a : ℝ) (c : ℕ) (C η : ℝ) : Prop :=
  0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (n : ℕ), 4 ≤ n →
      ∀ R E : Finset G, 0 < R.card → R.card ≤ n → 0 ∈ E → E.card ≤ n →
      law G n R E →
      ∃ D X Z : Finset G, D ⊆ R - R ∧ X ⊆ R ∧
        η * R.card ≤ X.card ∧
        (∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x - y ∈ D) ∧
        ball (n ^ 4) D ⊆ Z + ball (n ^ c) E ∧
        log Z.card ≤ C * (R.card : ℝ) ^ a * log (2 * n) ^ 2

theorem dense_of_links {d k i : ℕ} (hk : 2 ≤ k) (links : LinksAt d k i) :
    DenseAt (law 2 k) (1 / ((d : ℝ) + 1)) (5 * i + 6) (coverFactor i) (1 / slack i ^ 6) := by
  classical
  let a := 1 / ((d : ℝ) + 1)
  let c := 5 * i + 6
  let N := (i + 2) ^ (i + 1)
  let L := slack i ^ 6
  let C := linkCost i * L + (2 * (N : ℝ) ^ 2 + 1) * 4
  have ha : 0 < a := by unfold a; positivity
  have hl1 : 1 ≤ L := one_le_pow₀ (slack_one i)
  have hl0 := zero_lt_one.trans_le hl1
  have hCB : 0 ≤ linkCost i := by unfold linkCost; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have heta : 1 / L ≤ 1 := by rw [div_le_iff₀ hl0, one_mul]; exact hl1
  have hc : coverFactor i = C := by simp [coverFactor, C, L, N, slack]
  rw [hc]
  refine ⟨hC, one_div_pos.mpr hl0, heta, ?_⟩
  intro G gg dg n hn R E hr hR hzero hE hrow
  obtain ⟨hcl, hmore, hpart⟩ := ManyFold.reduce 2 hk G n R E hrow
  have hn2 : 2 ≤ n := by omega
  have hr1 : (1 : ℝ) ≤ R.card := by exact_mod_cast hr
  have hrα : 1 ≤ (R.card : ℝ) ^ a := Real.one_le_rpow hr1 ha.le
  have hl : 1 ≤ log (2 * n) := log_two_mul hn2
  by_cases hsmall : R.card ≤ N
  · refine ⟨R - R, R, ball (n ^ 4) (R - R), Subset.refl _, Subset.refl _, ?_, ?_, ?_, ?_⟩
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) heta
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hpart x hx
      exact ⟨y, hy, hxy, sub_mem_sub hx hy⟩
    · intro x hx
      exact mem_add.mpr ⟨x, hx, 0, zero_ball .., add_zero _⟩
    · have hd : ((R - R).card : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast card_sub_le.trans (Nat.mul_le_mul hsmall hsmall)
      apply (small_ball_log _ hn2).trans
      have hcoef : (2 * ((R - R).card : ℝ) + 1) * 4 ≤ C := by
        unfold C
        linarith only [hd, mul_nonneg hCB hl0.le]
      have k1 := le_mul_of_one_le_right hC.le hrα
      exact mul_le_mul (hcoef.trans k1) (le_self_pow₀ hl (by decide))
        (zero_le_one.trans hl) (hC.le.trans k1)
  have hN : 2 ≤ N := (show 2 ≤ i + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have hm : 2 ≤ R.card := by omega
  let α := slope a R.card i
  have hα : 0 ≤ α := add_nonneg ha.le (div_nonneg
    (log_nonneg hl1) (log_natCast_nonneg _))
  obtain ⟨r, c₀, hrB, hcB, hlinked⟩ := links ⟨G, n, hn, R, E, hr⟩ hmore
    (le_of_not_ge hsmall)
  obtain ⟨D, X, Z, hd, hx, hX, htouch, hcov, hlog⟩ :=
    uniform_linked_cover_local (R := R) (E := E) (r := r) (c₀ := c₀) hn2 hR hr hα
  have hrad : 4 * r + 6 + c₀ ≤ c := by dsimp only [c]; omega
  have hcost : linkCost r * L ≤ C := by
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have hrB' : (r : ℝ) ≤ i := by exact_mod_cast hrB
    unfold linkCost
    gcongr
    norm_num
  refine ⟨D, X, Z, hd, hx, ?_, htouch, ?_, ?_⟩
  · rw [hX, one_div, inv_mul_eq_div]
    exact hlinked
  · exact hcov.trans (add_subset_add (Subset.refl _)
      (ball_mono (Nat.pow_le_pow_right (by omega) hrad)))
  · unfold α at hlog
    rw [slope_eq a hm, ← mul_assoc] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (by positivity)) (sq_nonneg _))

theorem iterate_explicit (j : ℕ) {law : TableLaw} {α : ℝ} (hα : 0 < α)
    {c : ℕ} {C η : ℝ} (dense : DenseAt law α c C η) :
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      A.Nonempty → 4 ≤ A.card → ∀ x : ℝ,
      (∀ B : Parts A, B.H j + 1 < x → law G A.card B.R B.E) →
      x ≤ iterationFactor j c C η α * ((A.card : ℝ) ^ α * log (2 * A.card) ^ 3) := by
  obtain ⟨hC, hη, hη1, step⟩ := dense
  let K : ℝ := 2 * ((c : ℝ) + 3) / η
  have hK : 0 < K := by unfold K; positivity
  let q : ℝ := 1 - η / 2
  have hq : 0 < q := by unfold q; linarith
  have hq1 : q < 1 := by unfold q; linarith
  have hlogq : η / 2 ≤ -log q := by
    have he : q - 1 = -(η / 2) := by unfold q; ring
    linarith only [log_le_sub_one_of_pos hq, he]
  have hscale : ((c + 2 : ℕ) : ℝ) + 1 ≤ K * -log q := calc
    _ = K * (η / 2) := by
      unfold K
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogq hK.le
  have gap : 0 < 1 - q ^ α := sub_pos.mpr (rpow_lt_one hq.le hq1 hα)
  let D := (K + (j : ℝ) + 3) * C / (1 - q ^ α)
  have hD : 0 < D := by unfold D; positivity
  intro G _ _ A ha hn x localLaw
  let n := A.card
  let L : ℝ := log (2 * n)
  let budget : ℝ := (n : ℝ) ^ α * L ^ 3
  change x ≤ (D + 1) * budget
  have hn2 : 2 ≤ n := by unfold n; omega
  have hL1 : 1 ≤ L := log_two_mul hn2
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hbudget : 1 ≤ budget := one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hα.le) (one_le_pow₀ hL1)
  by_contra! hbig
  let P := D * L ^ 3
  have hP : 0 < P := by unfold P; positivity
  let Good (B : Parts A) :=
    B.H (scaleFrom j K B.R.card) + P * (B.R.card : ℝ) ^ α ≤ D * budget
  have hgood : Good (partsInit ha) := by
    unfold Good
    rw [partsInit_zero, zero_add]
    change P * (n : ℝ) ^ α ≤ D * budget
    exact le_of_eq (by unfold P budget; ring)
  let Fits (m : ℕ) := ∃ B : Parts A, Good B ∧ B.R.card = m
  classical
  have hex : ∃ m, Fits m := ⟨_, _, hgood, rfl⟩
  obtain ⟨B, hB, hmin⟩ := Nat.find_spec hex
  unfold Good at hB
  have hpos := B.pos ha
  have hR : B.R.card ≤ n := card_le_card B.sub
  have hj : B.H j ≤ D * budget := by
    have hm := B.H_mono hn (show j ≤ scaleFrom j K B.R.card by unfold scaleFrom; omega)
    have hp0 := mul_nonneg hP.le (rpow_nonneg (Nat.cast_nonneg B.R.card) α)
    linarith only [hm, hp0, hB]
  have hmid : B.H j + 1 < x := by linarith only [hj, hbudget, hbig]
  obtain ⟨D', X, Z, hd, hx, hsize, htouch, hcov, hlog⟩ :=
    step G n hn B.R B.E hpos hR B.zero B.size (localLaw B hmid)
  obtain ⟨V, hv, hcard, hdom⟩ := dominate hx htouch
  obtain ⟨B', hr, he⟩ := new_parts B ha hv hdom
  have hdec : (B'.R.card : ℝ) ≤ q * B.R.card := by
    have hcard' : (V.card : ℝ) * 2 + X.card ≤ (B.R.card : ℝ) * 2 := by exact_mod_cast hcard
    have hsize' : η * (B.R.card : ℝ) ≤ X.card := hsize
    have hrq : q * (B.R.card : ℝ) = B.R.card - η * B.R.card / 2 := by
      dsimp only [q]
      ring
    rw [hr, hrq]
    linarith only [hcard', hsize']
  have hlt : B'.R.card < B.R.card := Nat.cast_lt (α := ℝ) |>.mp
    (hdec.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hpos) hq1))
  apply Nat.find_min hex (show B'.R.card < Nat.find hex by omega)
  refine ⟨B', ?_, rfl⟩
  let a := scaleFrom j K B'.R.card
  have hpos' := B'.pos ha
  have hdrop : a + (c + 2) ≤ scaleFrom j K B.R.card := scale_drop_from j hK hq hscale hpos' hdec
  have hmono := B.H_mono hn hdrop
  have hd' : D'.card ≤ n ^ 2 := by
    rw [sq]
    exact (card_le_card hd).trans (card_sub_le.trans (Nat.mul_le_mul hR hR))
  have hstep : B'.H a ≤ B.H (a + (c + 2)) + ((a : ℝ) + 1) * log Z.card :=
    digit_cost hn hd' hcov he a
  have ha' : (a : ℝ) + 2 ≤ (K + (j : ℝ) + 3) * L := scale_bound_from j hK hn2 hpos' (card_le_card
      B'.sub)
  have hpay : ((a : ℝ) + 1) * log Z.card ≤ P * ((B.R.card : ℝ) ^ α - (B'.R.card : ℝ) ^ α) := calc
    _ ≤ ((K + (j : ℝ) + 3) * L) * (C * (B.R.card : ℝ) ^ α * L ^ 2) := mul_le_mul
      (by linarith only [ha']) hlog (log_natCast_nonneg _) (by positivity)
    _ = P * ((B.R.card : ℝ) ^ α - q ^ α * (B.R.card : ℝ) ^ α) := by
      have e : D * (1 - q ^ α) = (K + (j : ℝ) + 3) * C := div_mul_cancel₀ _ gap.ne'
      unfold P
      linear_combination -(L ^ 3 * (B.R.card : ℝ) ^ α) * e
    _ ≤ _ := by
      have le := Real.rpow_le_rpow (Nat.cast_nonneg _) hdec hα.le
      rw [mul_rpow hq.le (Nat.cast_nonneg _)] at le
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left le _) hP.le
  change B'.H a + P * (B'.R.card : ℝ) ^ α ≤ D * budget
  linarith only [hB, hmono, hstep, hpay]

theorem obstruction_of_links {p d k i : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (links : LinksAt d k i) (A : Finset (ZMod p)) (ha : A.Nonempty)
    (q : Uniform A 2 k) (hn : 4 ≤ A.card) :
    log p ≤ iterationFactor 10 (5 * i + 6) (coverFactor i) (1 / slack i ^ 6)
      (1 / ((d : ℝ) + 1)) * ((A.card : ℝ) ^ (1 / ((d : ℝ) + 1)) * log (2 * A.card) ^ 3) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero k := ⟨by omega⟩
  let a := 1 / ((d : ℝ) + 1)
  have ha' : 0 < a := by unfold a; positivity
  have step := iterate_explicit 10 ha' (dense_of_links hk links) (ZMod p) A ha hn
  let z := iterationFactor 10 (5 * i + 6) (coverFactor i) (1 / slack i ^ 6) a *
    ((A.card : ℝ) ^ a * log (2 * A.card) ^ 3)
  have ex : ∃ W : Parts A, W.H 10 + 1 < z + 1 ∧ ¬ law 2 k (ZMod p) A.card W.R W.E := by
    by_contra! no
    exact (lt_add_one z).not_ge (step (z + 1) no)
  obtain ⟨W, hw, fail⟩ := ex
  obtain ⟨E, _, sz, _, cost, X, hx, Y, hy, sy, r⟩ := obstruction_of_failure ha q hn W fail
  obtain ⟨_, _, _, _, lo, up⟩ := long_ball hn sz hx hy sy r
  have h := lo.trans up
  rw [Nat.card_eq_fintype_card, ZMod.card, hp.minFac_eq] at h
  refine (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr h)).trans (cost.trans ?_)
  change W.H 10 ≤ z
  linarith only [hw]

end
end Konyagin
