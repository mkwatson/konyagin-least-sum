/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Packet
public import Konyagin.Selection

/-! Local score comparisons for a pair of independent copies. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {T : Frame} {k : ℕ} {W I A : Type} [Fintype W] [Fintype I] [DecidableEq I] [DecidableEq A]

/-- The pointwise score of a word with a specified log alphabet size `c`.
Each prescribed position incurs charge `b`. -/
def gain (src : W → I → T.R) (x : W → A) (c b : ℝ) (w : W) (S : Finset I) :=
  logFreq (together x (proj src S)) w + c + S.card * (log T.R.card - b)

lemma gain_empty (src : W → I → T.R) (x : W → A) (c b : ℝ) (w : W) :
    gain src x c b w ∅ = logFreq x w + c := by
  have h : proj src ∅ = fun _ _ => none := by funext v i; simp [proj]
  simp [gain, h, logFreq, vol, box, together]

namespace Packet
variable (P : Packet T) (D : Rows 2 k T.R T.E (T.n ^ 3)) (b : ℝ)

/-- Score of the root in its own source word. -/
def value := gain P.src P.x (log T.R.card) b

/-- Score of both input roots in the concatenated word. -/
def joint := gain P.sources P.roots (2 * log T.R.card) b

/-- Score of the slot in a doubled experiment. -/
def slot (a : Slots k) := gain P.sources (P.out D a) (log T.R.card) b

lemma value_le (w : P.W) (S : Finset P.I) :
    P.value b w S ≤ log T.R.card - S.card * b := by
  have h := logFreq_mono (together P.x (proj P.src S)) (proj P.src S)
    (fun _ _ eq => (Prod.mk.inj eq).2) w
  unfold value gain
  linarith only [h, P.flat S w]

lemma joint_eq (w : P.W × P.W) (S : Finset (P.I ⊕ P.I)) :
    P.joint b w S = P.value b w.1 S.toLeft + P.value b w.2 S.toRight := by
  have eq := logFreq_product (together P.x (proj P.src S.toLeft))
    (together P.x (proj P.src S.toRight)) (together P.roots (proj P.sources S))
    (by
      intro v z
      simp only [together, Prod.mk.injEq, proj_eq]
      constructor
      · rintro ⟨h, e⟩
        exact ⟨⟨congrFun h 0, fun i hi => e _ (mem_toLeft.mp hi)⟩,
          ⟨congrFun h 1, fun i hi => e _ (mem_toRight.mp hi)⟩⟩
      · rintro ⟨⟨h, e⟩, ⟨h', e'⟩⟩
        refine ⟨by simp [roots, h, h'], ?_⟩
        rintro (i|i) hi
        · exact e i (mem_toLeft.mpr hi)
        · exact e' i (mem_toRight.mpr hi)) w
  have hc : (S.card : ℝ) = S.toLeft.card + (S.toRight.card : ℝ) := by
    exact_mod_cast card_toLeft_add_card_toRight.symm
  unfold joint value gain
  rw [eq, hc]
  ring

lemma usual_cut (a : Slots k) (B S : Finset (P.I ⊕ P.I)) (u : ℝ) :
    Usual (exp (-u)) (fun w =>
      P.slot D b a w S + P.joint b w B ≤
      P.slot D b a w (S ∩ B) + P.joint b w (S ∪ B) + u) := by
  apply (usual_submod (together (P.out D a) (proj P.sources S))
    (together P.roots (proj P.sources B)) (together (P.out D a) (proj P.sources (S ∩ B)))
    (together P.roots (proj P.sources (S ∪ B)))
    (fun _ _ h => Prod.ext ((Prod.mk.inj h).1) (
      proj_mono inter_subset_left (Prod.mk.inj h).2))
    (fun _ _ h => Prod.ext (congrArg (fun z => D.row a.1 z a.2) (Prod.mk.inj h).1) (
      proj_mono inter_subset_right (Prod.mk.inj h).2))
    (fun _ _ h k => Prod.ext ((Prod.mk.inj k).1) (
      proj_union (Prod.mk.inj h).2 (Prod.mk.inj k).2)) u).mono
  intro w hw
  have hc : ((S ∪ B).card : ℝ) + (S ∩ B).card = S.card + (B.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter S B
  unfold slot joint gain
  linarith only [hw, congrArg (· * (log T.R.card - b)) hc]

lemma usual_mixed {u : ℝ} (hu : (2 * Fintype.card P.I : ℝ) * log 4 ≤ u)
    (a : Slots k) (S V : Finset (P.I ⊕ P.I)) :
    Usual (exp (-u)) (fun w => Disjoint S V →
      P.joint b w S + P.slot D b a w V ≤ P.joint b w (S ∪ V) + 2 * u) := by
  apply (usual_submod (together P.roots (proj P.sources S))
    (together (P.out D a) (proj P.sources V)) (P.out D a)
    (together P.roots (proj P.sources (S ∪ V)))
    (fun _ _ h => congrArg (fun z => D.row a.1 z a.2) (Prod.mk.inj h).1)
    (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h k => Prod.ext ((Prod.mk.inj h).1) (
      proj_union (Prod.mk.inj h).2 (Prod.mk.inj k).2)) u).mono
  intro w hw dis
  have hroot : logFreq (P.out D a) w ≤ u - log T.R.card := by
    refine ((P.double D a).root w).trans (sub_le_sub ?_ le_rfl)
    change (Fintype.card ((P.J ⊕ P.J) ⊕ Unit) : ℝ) * _ ≤ _
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    rw [P.size, Nat.cast_add, Nat.cast_one] at hu
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
      (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))) hu
  unfold slot joint gain
  rw [card_union_of_disjoint dis, Nat.cast_add]
  linarith only [hw, hroot]

lemma usual_split (a : Slots k) (S V : Finset (P.I ⊕ P.I)) (u : ℝ) :
    Usual (5 * exp (-u)) (fun w =>
      P.slot D b a w S + P.slot D b (other a) w V + b * (S ∩ V).card ≤
      P.joint b w (S ∪ V) + 2 * u) := by
  let x := P.out D a
  let y := P.out D (other a)
  let q := proj P.sources (S ∪ V)
  let z := together (together x y) q
  have hc := usual_submod (together x (proj P.sources S))
    (together y (proj P.sources V)) (proj P.sources (S ∩ V)) z
    (fun _ _ h => proj_mono inter_subset_left (Prod.mk.inj h).2)
    (fun _ _ h => proj_mono inter_subset_right (Prod.mk.inj h).2)
    (fun _ _ h k => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj k).1)
      (proj_union (Prod.mk.inj h).2 (Prod.mk.inj k).2)) u
  have hl := usual_lift z (together P.roots q) 4 (by
    intro w
    have eq (v) (hv : v ∈ box z w) (t) (ht : t ∈ box z w) :=
      Prod.mk.inj (((in_box ..).mp hv).trans ((in_box ..).mp ht).symm)
    refine (card_image_of_refines (g := P.roots) ?_).trans
      (P.input_count D a _ fun v hv t ht => Prod.mk.inj (eq v hv t ht).1)
    exact fun v hv t ht e => Prod.ext e (eq v hv t ht).2) u
  apply ((hc.and hl).weaken (show exp (-u) + (↑(4 : ℕ) : ℝ) * exp (-u) ≤ 5 * exp (-u)
    by norm_num; linarith)).mono
  rintro w ⟨hw, hv⟩
  have hf : logFreq (proj P.sources (S ∩ V)) w ≤ -((S ∩ V).card * log T.R.card) :=
    (P.double D a).flat _ _
  have h : ((S ∪ V).card : ℝ) + (S ∩ V).card = S.card + (V.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter S V
  unfold slot joint gain
  dsimp only [q, x, y] at hw hv
  linarith only [hw, hv, hf, congrArg (· * (log T.R.card - b)) h]

/-- The observation of both endpoints factors through the two input roots. -/
lemma usual_loss (a z : Slots k) (S : Finset (P.I ⊕ P.I)) (u : ℝ) :
    Usual (exp (-u)) (fun w =>
      logFreq (together (together (P.out D z) (P.out D a)) (proj P.sources S)) w +
        logFreq P.roots w ≤ logFreq (together (P.out D z) (P.out D a)) w +
        logFreq (together P.roots (proj P.sources S)) w + u) := by
  let p := together (P.out D z) (P.out D a)
  have H := usual_submod (together p (proj P.sources S)) P.roots p
    (together P.roots (proj P.sources S)) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h => by simp only [p, out, together, h])
    (fun _ _ h k => Prod.ext k (Prod.mk.inj h).2) u
  exact H.mono fun _ hw => by rwa [add_comm (logFreq (together P.roots _) _)] at hw

/-- The additional comparisons used when the chosen blocks agree. -/
def LossBounds (u : ℝ) (w : P.W × P.W) : Prop :=
  -(2 * log T.R.card) - u ≤ logFreq P.roots w ∧
  (∀ a, -log T.R.card - u ≤ logFreq (P.out D a) w) ∧
  ∀ a z S, logFreq (together (together (P.out D z) (P.out D a)) (proj P.sources S)) w +
    logFreq P.roots w ≤ logFreq (together (P.out D z) (P.out D a)) w +
    logFreq (together P.roots (proj P.sources S)) w + u

/-- Number of scalar tests, counting a fourfold recovery test four times. -/
def tests (p k : ℕ) := (k * 2) * ((k * 2) * (2 ^ (p + p) * (2 ^ (p + p) * 10)))

lemma usual_scores {d j l : ℕ} {δ e u : ℝ} (B : Finset P.I) (hB : B.card = l)
    (hb : 0 ≤ b) (hM : log T.R.card ≤ (d + 1 : ℝ) * b) (hk : 0 < k)
    (hu : (2 * Fintype.card P.I : ℝ) * log 4 ≤ u) :
    Usual ((tests (Fintype.card P.I) k : ℝ) * exp (-u)) (fun w : P.W × P.W =>
      NearPeak d j δ e (P.value b w.1) B → NearPeak d j δ e (P.value b w.2) B →
      Scores d j l b δ e u (B.disjSum B) other (P.joint b w)
        (fun a => P.slot D b a w) ∧ P.LossBounds D u w) := by
  let C := B.disjSum B
  have h0 := usual_lower P.roots T.R.card T.labels_pos 2 (by
    refine le_trans (card_le_univ _) ?_
    simp) u
  have h1 (a) := usual_lower (P.out D a) T.R.card T.labels_pos 1
    ((card_le_univ _).trans (by simp)) u
  have batch := Usual.all fun a : Slots k => Usual.all fun z : Slots k =>
    Usual.all fun S : Finset (P.I ⊕ P.I) => Usual.all fun V : Finset (P.I ⊕ P.I) =>
      h0.and ((h1 a).and ((P.usual_cut D b a C S u).and
        ((P.usual_mixed D b hu (other a) S V).and
          ((P.usual_split D b a S V u).and (P.usual_loss D a z S u)))))
  refine (batch.weaken ?_).mono ?_
  · simp only [Slots, tests, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
      Fintype.card_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro w hw hL hR
  let a₀ : Slots k := (⟨0, hk⟩, 0)
  have lo (a) : -log T.R.card - u ≤ logFreq (P.out D a) w := by
    simpa using (hw a a ∅ ∅).2.1
  refine ⟨⟨by simp [hB, two_mul], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by simpa using (hw a₀ a₀ ∅ ∅).1, lo, fun a z S => (hw a z S ∅).2.2.2.2.2⟩⟩
  · intro S
    rw [P.joint_eq, ← hB, two_mul]
    exact add_le_add (hL _).1 (hR _).1
  · intro S
    rw [P.joint_eq, P.joint_eq, toLeft_disjSum, toRight_disjSum]
    linarith only [(hL S.toLeft).2, (hR S.toRight).2]
  · intro a
    rw [slot, gain_empty]
    linarith only [lo a]
  · intro a S hs
    have hs' : (d + 1 : ℝ) ≤ S.card := by exact_mod_cast hs
    exact ((P.double D a).value_le b w S).trans (sub_nonpos.mpr
      (hM.trans (mul_le_mul_of_nonneg_right hs' hb)))
  · exact fun a S => (hw a a S ∅).2.2.1
  · exact fun a S V => (hw a a S V).2.2.2.2.1
  · exact fun a S V => (hw a a S V).2.2.2.1

end Packet

end
end Konyagin
