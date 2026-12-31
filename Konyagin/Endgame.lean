/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Bounds

/-! Ordered representations and inversion of the cover bound. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section


variable {d k p i : ℕ}

/-- Converting the ordered count costs at most a factor of two, including
when the attained sum has a diagonal representation. -/
lemma uniform_of_ordered {G : Type} [AddCommGroup G] [DecidableEq G]
    (hd : 2 ≤ d) (A : Finset G) (ha : A.Nonempty)
    (many : ∀ t ∈ A + A, Nat.centralBinom d < #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t}) :
    4 ≤ A.card ∧ Uniform A 2 (blocks d 2 + 1) := by
  classical
  let U (t : G) := (A ×ˢ A).filter fun xy => xy.1 + xy.2 = t
  have first (t) : Set.InjOn Prod.fst (↑(U t) : Set (G × G)) := by
    intro a ha b hb e
    refine Prod.ext e (add_left_cancel (a := a.1) ?_)
    change a.1 = b.1 at e
    exact ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm).trans (by rw [e])
  constructor
  · obtain ⟨a, ha⟩ := ha
    have h := card_le_card_of_injOn Prod.fst (s := U (a + a)) (t := A)
      (fun _ hw => (mem_product.mp (mem_filter.mp hw).1).1) (first _)
    have hc := Nat.centralBinom_strictMono.monotone hd
    have h₂ : Nat.centralBinom 2 = 6 := by decide
    exact le_trans (by omega : 4 ≤ Nat.centralBinom d)
      ((many _ (mem_add.mpr ⟨a, ha, a, ha, rfl⟩)).le.trans h)
  intro t ht
  rw [two_smul] at ht
  let f (w : G × G) : Multiset G := w.1 ::ₘ w.2 ::ₘ 0
  refine ⟨(U t).image f, ?_, ?_⟩
  · have hF : multiplicity (U t) f ≤ 2 := by
      apply multiplicity_of_bound
      intro a _
      let V := (U t).filter fun w => f w = f a
      have maps : Set.MapsTo Prod.fst (↑V : Set (G × G)) (↑({a.1, a.2} : Finset G)) := by
        intro v hv
        have h : v.1 ∈ f a := by
          rw [← (mem_filter.mp hv).2]
          simp [f]
        simpa [f] using h
      exact (card_le_card_of_injOn _ maps
        ((first t).mono (show (↑V : Set (G × G)) ⊆ ↑(U t) from
          fun _ hw => (mem_filter.mp hw).1))).trans card_le_two
    have h := (card_le_image_mul_multiplicity (U t) f).trans (Nat.mul_le_mul_left _ hF)
    have h' : Nat.centralBinom d < (U t).card := many t ht
    have := blocks_pair d (by omega)
    omega
  intro v hv
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
  obtain ⟨h₁, eq⟩ := mem_filter.mp hw
  have ab := mem_product.mp h₁
  simpa [f, eq] using ab

lemma spare_log {H Y z : ℝ} (hH : 1 ≤ H) (hz : H ≤ z) (hY : 2 ≤ Y)
    (fit : (100 * z ^ 3) ^ 2 ≤ Y) :
    H * (40 * z ^ 2 + 3 * log H + 3 * log Y) < Y := by
  have h1 : 1 ≤ z := hH.trans hz
  have hy : 1 ≤ √Y := one_le_sqrt.mpr (by linarith)
  have hfit := le_sqrt_of_sq_le fit
  have hz3 := le_self_pow₀ h1 (show 3 ≠ 0 by decide)
  have hlog : log Y ≤ 2 * √Y := by
    have h := log_le_rpow_div (by linarith : 0 ≤ Y) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← sqrt_eq_rpow] at h
    linarith
  have h23 : z ≤ z ^ 2 := le_self_pow₀ h1 (by decide)
  have low : 0 ≤ H := by linarith
  have a : H * (40 * z ^ 2 + 3 * log H + 3 * log Y) ≤ z * (43 * z ^ 2 + 6 * √Y) := by
    exact (mul_le_mul_of_nonneg_left
      (show 40 * z ^ 2 + 3 * log H + 3 * log Y ≤ 43 * z ^ 2 + 6 * √Y by
        linarith only [log_le_self low, hz, h23, hlog]) low).trans
      (mul_le_mul_of_nonneg_right hz (by positivity))
  refine a.trans_lt ?_
  have hzy : 100 * z ≤ √Y := by linarith only [hz3, hfit]
  have hsq := sq_sqrt (show 0 ≤ Y by linarith)
  nlinarith only [hfit, hy, hsq, mul_le_mul_of_nonneg_right hzy (sqrt_nonneg Y),
    mul_le_mul_of_nonneg_right hy (sqrt_nonneg Y)]

lemma obstruction_contradiction {N X : ℝ} (hN : 1 ≤ N) (hX : 0 < X)
    (hy : 2 ≤ log X) (hd : d + 1 ≤ i)
    (fit : (100 * ((i : ℝ) + 2) ^ 3) ^ 2 ≤ log X)
    (size : N ≤ X ^ d)
    (obs : X ≤ slack i ^ 40 * (N ^ (1 / ((d : ℝ) + 1)) * log (2 * N) ^ 3)) : False := by
  have hp := zero_lt_one.trans_le hN
  have hL := log_pos (show 1 < 2 * N by linarith)
  have hs := slack_pos i
  have h := log_le_log hX obs
  rw [log_mul (pow_pos hs _).ne' (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_rpow hp, log_pow] at h
  push_cast at h
  have hn := log_le_log hp size
  rw [log_pow] at hn
  let H := (d : ℝ) + 1
  have hh : 1 ≤ H := by unfold H; simp
  have hh' := zero_lt_one.trans_le hh
  have hlog : log (log (2 * N)) ≤ log H + log (log X) := by
    rw [← log_mul hh'.ne' (by linarith)]
    apply log_le_log hL
    rw [log_mul (by norm_num) hp.ne']
    unfold H
    linarith only [log_le_self (show (0 : ℝ) ≤ 2 by norm_num), hn, hy]
  have hcost : log (slack i) ≤ ((i : ℝ) + 2) ^ 2 := by
    rw [slack, log_pow, Nat.cast_succ, sq]
    exact mul_le_mul (by linarith) (log_le_self (by positivity))
      (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity)
  have hz := spare_log hh (by
    have hd' : (d : ℝ) + 1 ≤ i := by exact_mod_cast hd
    unfold H
    linarith : H ≤ (i : ℝ) + 2) hy fit
  have hn' := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1 / H)
  have h' : log X ≤ 40 * ((i : ℝ) + 2) ^ 2 + (1 / H * (d * log X) +
      3 * (log H + log (log X))) := by
    change log X ≤ 40 * log (slack i) + (1 / H * log N + 3 * log (log (2 * N))) at h
    linarith only [h, hn', hlog, hcost]
  have hu := mul_le_mul_of_nonneg_left h' hh'.le
  rw [mul_add, mul_add H (1 / H * _), ← mul_assoc H (1 / H), mul_one_div_cancel hh'.ne'] at hu
  unfold H at hu hz
  linarith only [hu, hz]

/-- A single numerical constant works as soon as the double logarithm
of the prime is at least two. -/
theorem few_explicit (hp : p.Prime) (hY : 2 ≤ log (log p)) (hd : 2 ≤ d)
    (h : (d : ℝ) ≤ 1 / 1000 * log (log (log (log p))))
    (A : Finset (ZMod p)) (ha : A.Nonempty) (size : (A.card : ℝ) ≤ log p ^ d) :
    ∃ t ∈ A + A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = t} ≤ Nat.centralBinom d := by
  by_contra! many
  let k := blocks d 2 + 1
  obtain ⟨hk, hk', hq⟩ := quota_bounds hd
  obtain ⟨hi, hi'⟩ := index_lower d k
  obtain ⟨hn, q⟩ := uniform_of_ordered hd A ha many
  have obstruction := obstruction_of_links hp hk (quantitative_dense_links hd hk hq) A ha q hn
  have hN : 1 ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
  have hX : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hL : 0 ≤ log (2 * A.card) := log_nonneg (by linarith)
  apply obstruction_contradiction hN hX hY hi' (range_bound hd hk' hY h) size
  exact obstruction.trans (mul_le_mul_of_nonneg_right (iterationFactor_le hi hi') (by positivity))

end
end Konyagin
