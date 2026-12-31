/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Scores

/-! Finite cancellation on a shared block, using the sampling lemma of the pair law. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {T : Frame} {k : ℕ} {W A B I : Type} [Fintype W] [DecidableEq A] [DecidableEq B]
  [Fintype I] [DecidableEq I]

lemma vol_ratio (p : W → A) (q : W → B) (w : W) {c : ℝ} (hc : 0 < c)
    (h : logFreq p w ≤ logFreq q w + log c) : vol p w ≤ c * vol q w := by
  apply (log_le_log_iff (vol_pos ..) (mul_pos hc (vol_pos ..))).mp
  rw [log_mul hc.ne' (vol_pos ..).ne']
  unfold logFreq at h
  linarith only [h]

lemma usual_avoid (x : W → T.R) {L : ℝ} (hL : 1 ≤ L)
    (small : ∀ w, logFreq x w ≤ log L - log T.R.card)
    (D : Finset T.R) (few : (D.card : ℝ) < T.R.card / L ^ 6) :
    Usual L⁻¹ (fun w => x w ∉ D) := by
  classical
  have ml := T.labels_pos
  have m : (0 : ℝ) < T.R.card := by exact_mod_cast ml
  have lp : 0 < L := by linarith
  have hv (w) : vol x w ≤ L / T.R.card * Fintype.card W := by
    have h := vol_ratio x (fun _ => ()) w (div_pos lp m)
      (by rw [logFreq_const, zero_add, log_div lp.ne' m.ne']; exact small w)
    simpa [vol, box] using h
  intro V hV
  have maps : Set.MapsTo x ↑V ↑D := fun w hw => not_not.mp (hV w hw)
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ D, L / T.R.card * (Fintype.card W : ℝ) := by
      apply sum_le_sum
      intro i _
      rcases (V.filter fun w => x w = i).eq_empty_or_nonempty with h | ⟨w, hw⟩
      · rw [h, card_empty, Nat.cast_zero]; positivity
      rw [← (mem_filter.mp hw).2]
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ V)))).trans (hv w)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans (mul_le_mul_of_nonneg_right few.le (div_pos lp m).le) ?_
      calc
        _ = (L ^ 5)⁻¹ := by field_simp
        _ ≤ _ := by gcongr; exact le_self_pow₀ hL (by decide)

/-- The word of positions outside the assigned block. -/
def outsideWord (p : W → I → T.R) (S : Finset I) (w : W) (i : ↥(Sᶜ : Finset I)) := p w i

lemma outside_bound (p : W → I → T.R) (x : W → T.R) (S : Finset I) (w : W)
    (L b : ℝ) (hL : 0 < L)
    (near : ∀ U, gain p x (log T.R.card) b w U ≤ gain p x (log T.R.card) b w S + log L)
    (V : Finset ↥(Sᶜ : Finset I)) :
    vol (together (together x (proj p S)) (proj (outsideWord p S) V)) w ≤
      L * (exp b / T.R.card) ^ V.card * vol (together x (proj p S)) w := by
  let J := V.map (Function.Embedding.subtype (· ∈ (Sᶜ : Finset I)))
  have dis : Disjoint S J := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := mem_map.mp hj
    exact mem_compl.mp j.property hi
  have hJ : J.card = V.card := card_map _
  have hm := Nat.cast_pos (α := ℝ) |>.mpr T.labels_pos
  apply vol_ratio _ _ w (by positivity)
  have h := logFreq_mono (together (together x (proj p S)) (proj (outsideWord p S) V))
    (together x (proj p (S ∪ J))) (by
      intro v z he
      obtain ⟨hex, hev⟩ := Prod.mk.inj he
      refine Prod.ext (Prod.mk.inj hex).1 (proj_union (Prod.mk.inj hex).2 (proj_eq.mpr ?_))
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact proj_eq.mp hev j hj) w
  have hn := near (S ∪ J)
  unfold gain at hn
  rw [card_union_of_disjoint dis, hJ, Nat.cast_add] at hn
  rw [log_mul hL.ne' (by positivity), log_pow, log_div (exp_pos b).ne' hm.ne', log_exp]
  linarith only [hn, h]

namespace Packet
variable (P : Packet T) (D : Rows 2 k T.R T.E (T.n ^ 3)) {u b L : ℝ}

lemma caps_of_peak (a z : Slots k) (S : Finset (P.I ⊕ P.I)) (w : P.W × P.W)
    (hu : 2 * (Fintype.card P.I : ℝ) * log 4 ≤ u)
    (hL : 1 ≤ L) (huL : 2 * u ≤ log L) (hb : 6 * u ≤ b)
    (bounds : P.LossBounds D u w)
    (near : ∀ V, P.slot D b a w V ≤ P.slot D b a w S + log L)
    (gap : P.joint b w S ≤ P.slot D b a w S + b / 2) :
    Caps (P.out D a) (P.out D z) (proj P.sources S)
      (outsideWord P.sources S) (P.rest D a) L (exp b) T.R.card w := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hm := Nat.cast_pos (α := ℝ) |>.mpr T.labels_pos
  have hc : (Fintype.card ((P.J ⊕ P.J) ⊕ Unit) : ℝ) * log 4 ≤ u := by
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    rw [P.size, Nat.cast_add, Nat.cast_one] at hu
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
      (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))) hu
  refine ⟨outside_bound _ _ _ w L b hl near, ?_, ?_⟩
  · intro V
    apply vol_ratio _ _ w (by positivity)
    have hn : logFreq (together (P.out D a) (proj (P.rest D a) V)) w ≤
        u - (V.card + 1 : ℝ) * log T.R.card :=
      ((P.double D a).negative V w).trans (sub_le_sub hc le_rfl)
    rw [log_mul hl.ne' (by positivity), log_pow, log_div one_ne_zero hm.ne', log_one]
    linarith only [hn, bounds.2.1 a, huL]
  · have hr : logFreq (P.out D a) w ≤ u - log T.R.card :=
      ((P.double D a).root w).trans (sub_le_sub hc le_rfl)
    apply (log_le_log_iff (mul_pos (vol_pos ..) (vol_pos ..))
      (mul_pos (mul_pos (mul_pos hl (exp_pos _)) (vol_pos ..)) (vol_pos ..))).mp
    rw [log_mul (vol_pos ..).ne' (vol_pos ..).ne',
      log_mul (mul_pos (mul_pos hl (exp_pos _)) (vol_pos ..)).ne' (vol_pos ..).ne',
      log_mul (mul_pos hl (exp_pos _)).ne' (vol_pos ..).ne', log_mul hl.ne' (exp_pos _).ne',
      log_exp]
    have loss := bounds.2.2 a z S
    have low := bounds.1
    have hl0 := log_nonneg hL
    unfold joint slot gain at gap
    unfold logFreq at hr gap loss low
    linarith only [hr, gap, loss, low, hl0, hb]

lemma cancel_block (a z : Slots k) (S : Finset (P.I ⊕ P.I))
    (v x y : P.W × P.W) (hx : P.out D a x = P.out D a v) (hy : P.out D z y = P.out D z v)
    (he : proj P.sources S x = proj P.sources S y)
    {c : ℕ} (hc : 4 * Fintype.card P.I * T.n ^ 3 ≤ T.n ^ c) :
    (P.out D a v : T.G) - P.out D z v -
      ((∑ i, (letters (outsideWord P.sources S) (P.rest D z) x y i : T.G)) -
        ∑ i, (letters (outsideWord P.sources S) (P.rest D a) y x i : T.G)) ∈
          ball (T.n ^ c) T.E := by
  have eq : (∑ i ∈ S, (P.sources x i : T.G)) = ∑ i ∈ S, (P.sources y i : T.G) :=
    sum_congr rfl fun _ hi => congrArg Subtype.val (proj_eq.mp he _ hi)
  have ex := P.error_step D a x
  have ey := P.error_step D z y
  rw [← sum_add_sum_compl S, eq, hx] at ex
  rw [← sum_add_sum_compl S, hy] at ey
  have radius : Fintype.card ((P.J ⊕ P.J) ⊕ Unit) * T.n ^ 3 +
      Fintype.card ((P.J ⊕ P.J) ⊕ Unit) * T.n ^ 3 ≤ T.n ^ c := by
    refine le_trans ?_ hc
    rw [← add_mul, P.size, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Fintype.sum_sum_type, Point.letters, outsideWord, Sum.elim_inl, Sum.elim_inr]
  erw [sum_attach Sᶜ (fun i => (P.sources x i : T.G)),
    sum_attach Sᶜ (fun i => (P.sources y i : T.G))]
  simp only [Fintype.sum_sum_type] at ex ey
  apply ball_mono radius
  convert ball_sub ey ex using 1
  abel

end Packet

end
end Konyagin

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {T : Frame} {W Q I N : Type} [Fintype W] [DecidableEq Q]
  [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N] {c : ℕ} {α L b : ℝ}

lemma usual_same_of_caps (x y : W → T.R) (q : W → Q) (p : W → I → T.R)
    (f g : W → N → T.R) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (fit : L ^ 6 * exp b ≤ linkScale T.R α)
    (avoidance : Usual L⁻¹ (fun w => x w ∉
      UniformLinkedLabels T.R T.E T.n (Fintype.card (I ⊕ N)) c α))
    (cancel : ∀ v i j, x i = x v → y j = y v → q i = q j →
      (x v : T.G) - y v - ((∑ t, (Point.letters p g i j t : T.G)) -
        ∑ t, (Point.letters p f j i t : T.G)) ∈ ball (T.n ^ c) T.E) :
    Usual (4 * L⁻¹) (fun w => Caps x y q p f L (exp b) T.R.card w →
      Caps y x q p g L (exp b) T.R.card w → x w = y w) := by
  classical
  let U : Finset W := univ.filter fun w =>
    Caps x y q p f L (exp b) T.R.card w ∧
    Caps y x q p g L (exp b) T.R.card w
  let V := U.filter fun w =>
    vol (together x q) w ≤ L * (pool U x q w).card ∧
    vol (together y q) w ≤ L * (pool U y q w).card
  have hl := zero_lt_one.trans_le hL
  have h := (usual_density (together x q) U L hl).and
    ((usual_density (together y q) U L hl).and
      ((usual_density (together x y) V L hl).and avoidance))
  refine (h.weaken (by linarith only)).mono ?_
  rintro w ⟨h₁, h₂, h₃, avoid⟩ h₄ h₅
  by_contra ne
  have hw : w ∈ U := mem_filter.mpr ⟨mem_univ _, h₄, h₅⟩
  have hv : w ∈ V := mem_filter.mpr ⟨hw, h₁ hw, h₂ hw⟩
  let A := V ∩ box (together x y) w
  have inV {v} (h : v ∈ A) := mem_filter.mp (mem_inter.mp h).1
  have base (v) (h : v ∈ A) := (in_box ..).mp (mem_inter.mp h).2
  apply avoid
  refine mem_uniformLinkedLabels.mpr ⟨y w, link_of_caps U x y q p f
    g hL (one_le_exp hb) T.labels_pos fit
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
    A w (mem_inter.mpr ⟨hv, by simp⟩) ne base (h₃ hv) (fun _ h => (inV h).1)
      (fun _ h => (inV h).2.1) (fun _ h => (inV h).2.2) ?_⟩
  intro v hav i hi j hj
  have e : x v = x w ∧ y v = y w := Prod.mk.inj (base v hav)
  simp only [pool, mem_inter, in_box, together, Prod.mk.injEq] at hi hj
  exact cancel w i j (hi.2.1.trans e.1) (hj.2.1.trans e.2) (hi.2.2.trans hj.2.2.symm)


namespace Packet
variable {k : ℕ} (P : Packet T) (D : Rows 2 k T.R T.E (T.n ^ 3))

/-- Apart from at most four discarded fractions, two slots with these
projection bounds have the same value if the linked set is small. -/
lemma usual_same (a z : Slots k) (S : Finset (P.I ⊕ P.I)) {c : ℕ} {α : ℝ}
    (hc : 4 * Fintype.card P.I * T.n ^ 3 ≤ T.n ^ c) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (fit : L ^ 6 * exp b ≤ linkScale T.R α)
    (small : ∀ w, logFreq (P.out D a) w ≤ log L - log T.R.card)
    (few : ∀ r ≤ 4 * Fintype.card P.I,
      ((UniformLinkedLabels T.R T.E T.n r c α).card : ℝ) < T.R.card / L ^ 6) :
    Usual (4 * L⁻¹) (fun w =>
      Caps (P.out D a) (P.out D z) (proj P.sources S)
        (outsideWord P.sources S) (P.rest D a) L (exp b) T.R.card w →
      Caps (P.out D z) (P.out D a) (proj P.sources S)
        (outsideWord P.sources S) (P.rest D z) L (exp b) T.R.card w →
      P.out D a w = P.out D z w) := by
  let r := Fintype.card (↥(Sᶜ : Finset (P.I ⊕ P.I)) ⊕ ((P.J ⊕ P.J) ⊕ Unit))
  have hr : r ≤ 4 * Fintype.card P.I := by
    simp only [r, Fintype.card_sum, Fintype.card_coe, card_compl, Fintype.card_unit, P.size]
    omega
  exact usual_same_of_caps (P.out D a) (P.out D z) (proj P.sources S)
    (outsideWord P.sources S) (P.rest D a) (P.rest D z) hL hb fit
    (usual_avoid _ hL small _ (few r hr)) (fun v i j hx hy he =>
      P.cancel_block D a z S v i j hx hy he hc)

end Packet

end
end Konyagin
