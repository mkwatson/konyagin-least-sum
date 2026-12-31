/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Cancellation

/-! A decrease on an event of explicitly bounded probability. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section


variable {T : Frame} {k l : ℕ}

/-- If each column partitions a fixed set into two equally large blocks, two
slots carry the same block but different labels. -/
lemma slot_clash {I : Type} [DecidableEq I] (D : Rows 2 k T.R T.E (T.n ^ 3))
    (v : Fin 2 → T.R) (hk : 2 ≤ k) (hquota : 0 < l → blocks l 2 < k)
    (S : Slots k → Finset I) (B : Finset I) (size : ∀ a, (S a).card = l)
    (split : ∀ a, Disjoint (S a) (S (other a))) (cover : ∀ a, S a ∪ S (other a) = B) :
    ∃ a z : Slots k, S a = S z ∧ D.row a.1 v a.2 ≠ D.row z.1 v z.2 := by
  classical
  by_contra! same
  let x (a : Slots k) := (D.row a.1 v a.2 : T.G)
  let lab (M : Multiset I) : T.G :=
    if h : ∃ a, (S a).val = M then x h.choose else 0
  have key (a) : lab (S a).val = x a := by
    have h : ∃ z, (S z).val = (S a).val := ⟨a, rfl⟩
    unfold lab
    rw [dite_eq_left h]
    exact congrArg Subtype.val (same _ _ (Finset.val_injective h.choose_spec))
  by_cases pos : 0 < l
  · obtain ⟨F, count, fill⟩ := partition_labels lab pos 2 B.val
    have mem (i : Fin k) : bag (D.row i v) ∈ F := by
      let A := S (i, 0)
      let C := S (i, 1)
      have dis : Disjoint A C := split (i, 0)
      have e : A.val + C.val = B.val := by
        rw [← disjUnion_val _ _ dis, disjUnion_eq_union]
        exact congrArg Finset.val (cover (i, 0))
      have h := fill (A.val ::ₘ C.val ::ₘ 0) (by simp)
        (by simp [A, C, size]) (by simpa using e)
      simpa [A, C, key, x, bag, List.ofFn_succ] using! h
    have le := card_le_card_of_injOn (fun i => bag (D.row i v))
      (s := univ) (t := F) (fun i _ => mem i) (D.distinct v).injOn
    rw [card_univ, Fintype.card_fin] at le
    exact (hquota pos).not_ge (le.trans count)
  · have h (a) := card_eq_zero.mp ((size a).trans (Nat.eq_zero_of_le_zero (not_lt.mp pos)))
    have one : Subsingleton (Fin k) := ⟨fun i j => D.distinct v (by
      have eq : D.row i v = D.row j v := funext fun t => same (i, t) (j, t) (by simp [h])
      exact congrArg bag eq)⟩
    have le := Fintype.card_le_one_iff_subsingleton.mpr one
    rw [Fintype.card_fin] at le
    omega


/-- Total number of comparisons including the three fibre restrictions
and the excluded labels. -/
def checks (p k : ℕ) : ℕ :=
  Packet.tests p k + (k * 2) * ((k * 2) * (2 ^ (p + p) * 4))

/-- Number of possible new states when the level is at most `t`. -/
def choices (p k t : ℕ) : ℕ := k * 2 * ((t + 1) * 2 ^ (p + p))

namespace Packet
variable (P : Packet T) (D : Rows 2 k T.R T.E (T.n ^ 3))
  {u b L δ e : ℝ} {d j c : ℕ} {α : ℝ}

/-- Given two records with the same selected block, almost every doubled
record admits a state of smaller cost. -/
lemma usual_decrease (B : Finset P.I) (hl : B.card ≤ d)
    (hδ : 0 < δ) (hb : 16 * (4 : ℝ) ^ d * δ ≤ b)
    (hm : log T.R.card ≤ (d + 1 : ℝ) * b)
    (hu : 2 * (Fintype.card P.I : ℝ) * log 4 ≤ u) (hu0 : 0 ≤ u)
    (he : 0 ≤ e) (hed : 2 * e + u ≤ δ)
    (hL : 1 ≤ L) (huL : 2 * u ≤ log L) (heL : 2 * e + u ≤ log L)
    (hk : 2 ≤ k) (hq : ∀ i, 0 < i → i ≤ d → blocks i 2 < k)
    (hc : 4 * Fintype.card P.I * T.n ^ 3 ≤ T.n ^ c)
    (fit : L ^ 6 * exp b ≤ linkScale T.R α)
    (few : ∀ r ≤ 4 * Fintype.card P.I,
      ((UniformLinkedLabels T.R T.E T.n r c α).card : ℝ) < T.R.card / L ^ 6) :
    Usual (checks (Fintype.card P.I) k * exp (-u)) (fun w : P.W × P.W =>
      NearPeak d j δ e (P.value b w.1) B → NearPeak d j δ e (P.value b w.2) B →
      ∃ a j', ∃ S : Finset (P.I ⊕ P.I), Earlier d j B.card j' S.card ∧
        NearPeak d j' δ (2 * e + u) (P.slot D b a w) S) := by
  have h₁ : δ ≤ 4 ^ d * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))
  have hb' : 6 * u ≤ b := by linarith only [h₁, hb, hed, he, hδ]
  have hb0 : 0 ≤ b := by linarith only [hb', hu0]
  have small (a : Slots k) (w : P.W × P.W) :
      logFreq (P.out D a) w ≤ log L - log T.R.card := by
    refine ((P.double D a).root w).trans (sub_le_sub ?_ le_rfl)
    change (Fintype.card ((P.J ⊕ P.J) ⊕ Unit) : ℝ) * _ ≤ _
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    rw [P.size, Nat.cast_add, Nat.cast_one] at hu
    refine le_trans ?_ (show u ≤ log L by linarith only [hu0, huL])
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
      (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))) hu
  have htest := P.usual_scores D b (j := j) (δ := δ) (e := e) B rfl hb0 hm (by omega) hu
  have hco := Usual.all fun a => Usual.all fun z => Usual.all fun S =>
    P.usual_same D a z S hc hL hb0 fit (small a) few
  refine ((htest.and hco).weaken ?_).mono ?_
  · have hi : L⁻¹ ≤ exp (-u) := by
      rw [exp_neg]
      exact inv_anti₀ (exp_pos u)
        ((le_log_iff_exp_le (zero_lt_one.trans_le hL)).mp (by linarith only [huL, hu0]))
    simp only [checks, Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
      Fintype.card_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      add_mul, mul_assoc]
    gcongr
  rintro w ⟨h, eq⟩ left right
  obtain ⟨scores, bounds⟩ := h left right
  rcases peak_or_partition scores hl hδ hb hu0 he hed with h | ⟨S, spec⟩
  · exact h
  obtain ⟨a, z, hS, ne⟩ := slot_clash (T := T) D (P.roots w) hk
    (fun h => hq _ h hl) S (B.disjSum B) (fun i => (spec i).1)
    (fun i => (spec i).2.1) (fun i => (spec i).2.2.1)
  have cap (i t : Slots k) := P.caps_of_peak D i t (S i) w hu hL huL hb' bounds
    (fun V => ((spec i).2.2.2.1 V).trans (add_le_add le_rfl heL)) (spec i).2.2.2.2
  have hz := cap z a
  rw [← hS] at hz
  exact (ne (eq a z (S a) (cap a z) hz)).elim

lemma extract_decrease {r s t : ℝ} {n : ℕ} (B : Finset P.I) (V : Finset P.W)
    (hs : 0 ≤ s) (hv : r * Fintype.card P.W ≤ V.card) (hr : 0 ≤ r)
    (peaks : ∀ w ∈ V, NearPeak d j δ e (P.value b w) B)
    (hj : j * (d + 1) + B.card ≤ n)
    (step : Usual t (fun w : P.W × P.W =>
      NearPeak d j δ e (P.value b w.1) B → NearPeak d j δ e (P.value b w.2) B →
      ∃ a j', ∃ S : Finset (P.I ⊕ P.I), Earlier d j B.card j' S.card ∧
        NearPeak d j' δ (2 * e + u) (P.slot D b a w) S))
    (cost : t + choices (Fintype.card P.I) k n * s < r * r) :
    ∃ a j', ∃ S : Finset (P.I ⊕ P.I), Earlier d j B.card j' S.card ∧
      ∃ U : Finset (P.W × P.W), s * Fintype.card (P.W × P.W) ≤ U.card ∧
        ∀ w ∈ U, NearPeak d j' δ (2 * e + u) (P.slot D b a w) S := by
  classical
  let A := Slots k × Fin (n + 1) × Finset (P.I ⊕ P.I)
  let q (i : A) (w : P.W × P.W) := Earlier d j B.card i.2.1 i.2.2.card ∧
    NearPeak d i.2.1 δ (2 * e + u) (P.slot D b i.1 w) i.2.2
  have cover (w) (hw : w ∈ V ×ˢ V) (h :
      NearPeak d j δ e (P.value b w.1) B → NearPeak d j δ e (P.value b w.2) B →
      ∃ a j', ∃ S : Finset (P.I ⊕ P.I), Earlier d j B.card j' S.card ∧
        NearPeak d j' δ (2 * e + u) (P.slot D b a w) S) : ∃ i, q i w := by
    obtain ⟨a, j', S, hS, hn⟩ := h (peaks _ (mem_product.mp hw).1) (peaks _ (mem_product.mp hw).2)
    have hl := Nat.le_mul_of_pos_right j' (show 0 < d + 1 by omega)
    have lt := hS.2
    exact ⟨(a, ⟨j', by omega⟩, S), hS, hn⟩
  have hp : 0 < Fintype.card P.W := by rw [P.pop]; exact pow_pos T.labels_pos _
  have hp' : (0 : ℝ) < Fintype.card (P.W × P.W) := by
    rw [Fintype.card_prod]; positivity
  obtain ⟨⟨a, j', S⟩, h⟩ := step.extract (s := s) (V ×ˢ V) q cover (by
    rw [show Fintype.card A = choices (Fintype.card P.I) k n by
      simp only [A, Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
        Fintype.card_sum, choices]]
    refine (mul_lt_mul_of_pos_right cost hp').trans_le ?_
    rw [card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
    exact mul_self_le_mul_self (mul_nonneg hr (Nat.cast_nonneg _)) hv)
  let U := @Finset.filter _ (q (a, j', S)) (fun _ => Classical.propDecidable _) univ
  have pos : U.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((mul_nonneg hs hp'.le).trans_lt h))
  obtain ⟨w, hw⟩ := pos
  have good {w} (hw : w ∈ U) := (@mem_filter _ (q (a, j', S))
    (fun _ => Classical.propDecidable _) univ w).mp hw
  exact ⟨a, j', S, (good hw).2.1, U, h.le, fun _ hv => (good hv).2.2⟩

end Packet

lemma start_peak (b δ e : ℝ) (j d : ℕ) (T : Frame) (hb : 0 ≤ b) (hx : b ≤ log T.R.card) (he : 0 ≤ e)
    (hδ : 0 ≤ δ) (hm : log T.R.card ≤ ((j : ℝ) - 1) * δ) (w : T.R) :
    NearPeak d j δ e ((Packet.start T).value b w) univ := by
  have eq (S : Finset Unit) : (Packet.start T).value b w S =
      S.card * (log T.R.card - b) := by
    let x := together (id : T.R → T.R) (proj (fun u : T.R => fun _ : Unit => u) S)
    have hv : box x w = {w} := by
      ext y
      rw [in_box, mem_singleton]
      exact ⟨fun h => congrArg Prod.fst h, by rintro rfl; rfl⟩
    change logFreq x w + log T.R.card + _ = _
    simp only [logFreq, vol, hv, card_singleton, Nat.cast_one, log_one, Fintype.card_coe,
      zero_sub, neg_add_cancel, zero_add]
    rfl
  change ∀ S : Finset Unit, _
  intro S
  change (Packet.start T).value b w S ≤ ceilingAt d j ((univ : Finset Unit).card) δ ∧
    (Packet.start T).value b w S ≤ (Packet.start T).value b w (univ : Finset Unit) + e
  simp only [eq, card_univ, Fintype.card_unit, Nat.cast_one, one_mul]
  have hs : (S.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_univ S).trans (by simp)
  have hv := mul_le_of_le_one_left (sub_nonneg.mpr hx) hs
  refine ⟨hv.trans ?_, hv.trans (le_add_of_nonneg_right he)⟩
  exact ((sub_le_self _ hb).trans hm).trans (le_add_of_nonneg_right (by positivity))

end
end Konyagin
