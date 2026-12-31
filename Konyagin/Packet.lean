/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Konyagin.Counting
public import Mathlib.Tactic.Abel

/-! Two copies of a finite expansion and the fibres of their output. -/

@[expose] public section

open Finset Real Green27.Coincidence Green27.M4 Green27.M4.Trail
open Green27.M4.Trail.Point Green27.M4.Trail.ManyFold
open scoped Pointwise
namespace Konyagin
noncomputable section

variable {T : Frame} {k : ℕ} {W I A B : Type} [Fintype W] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B]

open scoped Classical in
omit [DecidableEq I] in
/-- A family of alternatives covering a large event on the good records
has at least one member of the indicated mass. -/
lemma Usual.extract {r s : ℝ} {P : W → Prop} (h : Usual r P) (S : Finset W)
    (q : I → W → Prop) (cover : ∀ w ∈ S, P w → ∃ i, q i w)
    (mass : (r + Fintype.card I * s) * Fintype.card W < S.card) :
    ∃ i, s * Fintype.card W < ((univ.filter (q i)).card : ℝ) := by
  by_contra! bad
  have each (i : I) : Usual s (fun w => ¬ q i w) := by
    intro V hv
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (bad i)
    exact fun w hw => mem_filter.mpr ⟨mem_univ _, not_not.mp (hv w hw)⟩
  apply mass.not_ge
  apply h.and (Usual.all each) S
  rintro w hw ⟨hp, hn⟩
  obtain ⟨i, hi⟩ := cover w hw hp
  exact hn i hi

lemma logFreq_mono (p : W → A) (q : W → B)
    (sub : ∀ v w, p v = p w → q v = q w) (w : W) : logFreq p w ≤ logFreq q w := by
  exact sub_le_sub (log_le_log (vol_pos ..) (vol_sub p q sub w)) le_rfl

lemma logFreq_product (p q : W → A) (r : W × W → B)
    (eq : ∀ v w, r v = r w ↔ p v.1 = p w.1 ∧ q v.2 = q w.2)
    (w : W × W) : logFreq r w = logFreq p w.1 + logFreq q w.2 := by
  have hb : box r w = box p w.1 ×ˢ box q w.2 := by
    ext v
    simp [eq]
  have hw : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨w.1⟩)
  have hv : vol r w = vol p w.1 * vol q w.2 := by
    simp [vol, hb]
  unfold logFreq
  rw [hv, log_mul (vol_pos ..).ne' (vol_pos ..).ne', Fintype.card_prod, Nat.cast_mul,
    log_mul hw.ne' hw.ne']
  ring

/-- Counting the unprescribed positions gives a log-volume bound. -/
lemma projected_volume {m c a : ℕ} (hm : 0 < m) (hc : 0 < c)
    (hW : Fintype.card W = m ^ (Fintype.card I + a))
    [Fintype B] (hB : Fintype.card B = m) (f : W → A)
    (n : W → I → B) (mul : multiplicity univ (together f n) ≤ c)
    (S : Finset I) (w : W) :
    logFreq (together f (proj n S)) w ≤ log c - ((S.card : ℝ) + a) * log m := by
  let V := box (together f (proj n S)) w
  let tail (v : W) (i : ↥(Sᶜ : Finset I)) := n v i
  have bound : V.card ≤ (univ : Finset (↥(Sᶜ : Finset I) → B)).card * c := by
    refine (card_via_map (together f n) tail (fun _ _ => mem_univ _) ?_).trans
      (Nat.mul_le_mul_left _ ((multiplicity_sub (subset_univ _) _).trans mul))
    intro v hv z hz e
    have eq := (in_box ..).mp hv |>.trans ((in_box ..).mp hz).symm
    obtain ⟨ef, en⟩ := Prod.mk.inj eq
    apply Prod.ext ef
    change n v = n z
    ext i
    by_cases hi : i ∈ S
    · exact proj_eq.mp en i hi
    · exact congrFun e ⟨i, mem_compl.mpr hi⟩
  rw [card_univ, Fintype.card_fun, hB, Fintype.card_coe, card_compl] at bound
  have hv : vol (together f (proj n S)) w ≤
      (m : ℝ) ^ (Fintype.card I - S.card) * c := by
    unfold vol
    exact_mod_cast bound
  have hlog := log_le_log (vol_pos ..) hv
  unfold logFreq
  rw [hW, Nat.cast_pow, log_pow, Nat.cast_add]
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_sub (card_le_univ _)] at hlog
  linarith only [hlog]

/-- A finite expansion with a complete source word and bounded recovery cost. -/
structure Packet (T : Frame) where
  /-- Records. -/
  W : Type
  /-- Positive positions. -/
  I : Type
  /-- Negative positions. -/
  J : Type
  [fw : Fintype W]
  [fi : Fintype I]
  [fj : Fintype J]
  [dw : DecidableEq W]
  [di : DecidableEq I]
  [dj : DecidableEq J]
  /-- Source word. -/
  src : W → I → T.R
  /-- Root. -/
  x : W → T.R
  /-- Negative letters. -/
  neg : W → J → T.R
  size : Fintype.card I = Fintype.card J + 1
  pop : Fintype.card W = T.R.card ^ Fintype.card I
  inj : Function.Injective src
  mult : multiplicity univ (together x neg) ≤ 4 ^ Fintype.card J
  error : ∀ w, ((∑ i, (src w i : T.G)) - (x w : T.G)) - ∑ i, (neg w i : T.G) ∈
    ball (Fintype.card J * T.n ^ 3) T.E

attribute [instance] Packet.fw Packet.fi Packet.fj Packet.dw Packet.di Packet.dj

abbrev Slots (k : ℕ) := Fin k × Fin 2

/-- The other slot in the same column. -/
def other (a : Slots k) : Slots k := (a.1, 1 - a.2)

namespace Packet

variable (P : Packet T) (D : Rows 2 k T.R T.E (T.n ^ 3))

lemma flat (S : Finset P.I) (w : P.W) :
    logFreq (proj P.src S) w ≤ -(S.card * log T.R.card) := by
  let c (_ : P.W) := ()
  have mul : multiplicity univ (together c P.src) ≤ 1 := by
    apply multiplicity_of_bound
    intro v _
    apply card_le_one.mpr
    intro x hx y hy
    exact P.inj (congrArg Prod.snd ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have e := projected_volume (a := 0) T.labels_pos (by decide) P.pop
    (Fintype.card_coe T.R) c P.src mul S w
  have h := logFreq_mono (proj P.src S) (together c (proj P.src S))
    (fun _ _ he => Prod.ext rfl he) w
  simpa using h.trans e

lemma negative (S : Finset P.J) (w : P.W) :
    logFreq (together P.x (proj P.neg S)) w ≤
      Fintype.card P.J * log 4 - (S.card + 1 : ℝ) * log T.R.card := by
  have h := projected_volume (a := 1) T.labels_pos (by positivity)
    (P.pop.trans (by rw [P.size])) (Fintype.card_coe T.R) P.x P.neg P.mult S w
  simpa [log_pow] using h

lemma root (w : P.W) :
    logFreq P.x w ≤ Fintype.card P.J * log 4 - log T.R.card := by
  have h := logFreq_mono P.x (together P.x (proj P.neg ∅))
    (fun v z he => Prod.ext he (show proj P.neg ∅ v = proj P.neg ∅ z by funext i; simp [proj])) w
  simpa using h.trans (P.negative ∅ w)

/-- Independent input roots. -/
def roots (w : P.W × P.W) : Fin 2 → T.R := ![P.x w.1, P.x w.2]

/-- Concatenate the two source words. -/
def sources (w : P.W × P.W) : P.I ⊕ P.I → T.R := Sum.elim (P.src w.1) (P.src w.2)

/-- A prescribed output slot. -/
def out (a : Slots k) (w : P.W × P.W) := D.row a.1 (P.roots w) a.2

/-- Record all the other letters in this expansion. -/
def rest (a : Slots k) (w : P.W × P.W) : (P.J ⊕ P.J) ⊕ Unit → T.R :=
  Sum.elim (Sum.elim (P.neg w.1) (P.neg w.2)) (fun _ => P.out D (other a) w)

lemma column_eq (a : Slots k) (v w : P.W × P.W)
    (h : P.out D a v = P.out D a w) (h' : P.out D (other a) v = P.out D (other a) w) :
    D.row a.1 (P.roots v) = D.row a.1 (P.roots w) := by
  rcases a with ⟨j, i⟩
  fin_cases i <;> funext t <;> fin_cases t
  · exact h
  · exact h'
  · exact h'
  · exact h

lemma input_count (a : Slots k) (S : Finset (P.W × P.W))
    (eq : ∀ v ∈ S, ∀ w ∈ S, P.out D a v = P.out D a w ∧
      P.out D (other a) v = P.out D (other a) w) : (S.image P.roots).card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with e | ⟨w, hw⟩
  · simp [e]
  refine le_trans (card_le_card ?_) ((fibre_le_mult univ (D.row a.1)
    (D.row a.1 (P.roots w))).trans (D.toSelection.fibres a.1 _))
  rintro _ hv'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
  exact mem_filter.mpr ⟨mem_univ _, P.column_eq D a v w (eq v hv w hw).1 (eq v hv w hw).2⟩

lemma mult_step (a : Slots k) :
    multiplicity univ (together (P.out D a) (P.rest D a)) ≤
      4 ^ Fintype.card ((P.J ⊕ P.J) ⊕ Unit) := by
  apply multiplicity_of_bound
  intro w _
  let V := box (together (P.out D a) (P.rest D a)) w
  let f := together P.x P.neg
  let g (v : P.W × P.W) := (f v.1, f v.2)
  have eq (v) (hv : v ∈ V) (z) (hz : z ∈ V) :=
    Prod.mk.inj (((in_box ..).mp hv).trans ((in_box ..).mp hz).symm)
  have hm : (V.image g).card ≤ 4 := by
    refine (card_image_of_refines (g := P.roots) ?_).trans (P.input_count D a V ?_)
    · intro v hv z hz h
      have en := (eq v hv z hz).2
      exact Prod.ext (Prod.ext (congrFun h 0) (funext fun i => congrFun en (.inl (.inl i))))
        (Prod.ext (congrFun h 1) (funext fun i => congrFun en (.inl (.inr i))))
    · intro v hv z hz
      exact ⟨(eq v hv z hz).1, congrFun (eq v hv z hz).2 (.inr ())⟩
  have hp : multiplicity V g ≤ 4 ^ Fintype.card P.J * 4 ^ Fintype.card P.J := by
    apply multiplicity_of_bound
    intro v _
    have hb (x : P.W) : (box f x).card ≤ 4 ^ Fintype.card P.J :=
      (fibre_le_mult univ f _).trans P.mult
    refine (card_le_card ?_).trans ((card_product (box f v.1) (box f v.2)).trans_le
      (Nat.mul_le_mul (hb _) (hb _)))
    intro z hz
    exact mem_product.mpr ⟨(in_box ..).mpr (congrArg Prod.fst (mem_filter.mp hz).2),
      (in_box ..).mpr (congrArg Prod.snd (mem_filter.mp hz).2)⟩
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, pow_succ', pow_add]
  exact (card_le_image_mul_multiplicity V g).trans (Nat.mul_le_mul hm hp)

lemma error_step (a : Slots k) (w : P.W × P.W) :
    ((∑ i, (P.sources w i : T.G)) - (P.out D a w : T.G)) - ∑ i, (P.rest D a w i : T.G) ∈
      ball (Fintype.card ((P.J ⊕ P.J) ⊕ Unit) * T.n ^ 3) T.E := by
  have err := D.err a.1 (P.roots w)
  have he : (∑ i, (D.row a.1 (P.roots w) i : T.G)) =
      (P.out D a w : T.G) + P.out D (other a) w := by
    rw [Fin.sum_univ_two]
    rcases a with ⟨j, i⟩
    fin_cases i
    · rfl
    · exact add_comm ..
  rw [he, Fin.sum_univ_two] at err
  change (P.x w.1 : T.G) + P.x w.2 - _ ∈ _ at err
  simp only [sources, rest, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, Fintype.card_sum, Fintype.card_unit, add_mul, one_mul]
  convert ball_add (ball_add (P.error w.1) (P.error w.2)) err using 1
  abel

/-- A single uniformly sampled letter. -/
def start (T : Frame) : Packet T where
  W := T.R
  I := Unit
  J := Empty
  src w _ := w
  x := id
  neg _ := Empty.elim
  size := by simp
  pop := by simp
  inj := fun _ _ h => congrFun h ()
  mult := by
    simp only [Fintype.card_empty, pow_zero]
    apply multiplicity_of_bound
    exact fun w _ => card_le_one.mpr fun _ hv _ hz =>
      congrArg Prod.fst ((mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm)
  error := by simp [zero_ball]

/-- Keep the indicated slot after matching two independent copies. -/
def double (a : Slots k) : Packet T where
  W := P.W × P.W
  I := P.I ⊕ P.I
  J := (P.J ⊕ P.J) ⊕ Unit
  src := P.sources
  x := P.out D a
  neg := P.rest D a
  size := by simp [P.size]; omega
  pop := by simp [P.pop, pow_add]
  inj := fun _ _ h => Prod.ext
    (P.inj (funext fun i => congrFun h (.inl i)))
    (P.inj (funext fun i => congrFun h (.inr i)))
  mult := P.mult_step D a
  error := P.error_step D a

end Packet

end
end Konyagin
