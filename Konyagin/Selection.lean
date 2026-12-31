/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Finite descent on the score level and the size of the selected block. -/

@[expose] public section

open Finset
namespace Konyagin

noncomputable section

variable {I A : Type} [Finite I] [DecidableEq I]

/-- Score window for a block of size `l` at level `j`. -/
def ceilingAt (d j l : ℕ) (δ : ℝ) : ℝ :=
  ((j : ℝ) - 1) * δ + 4 ^ (d - l) * δ

/-- The score is bounded everywhere and is nearly maximized on the given block. -/
def NearPeak (d j : ℕ) (δ e : ℝ) (g : Finset I → ℝ) (S : Finset I) : Prop :=
  ∀ U, g U ≤ ceilingAt d j S.card δ ∧ g U ≤ g S + e

/-- A smaller state costs at least one unit less, even when the block size resets. -/
def Earlier (d j l j' l' : ℕ) : Prop :=
  l' ≤ d ∧ j' * (d + 1) + l' < j * (d + 1) + l

/-- The estimates needed at a single record of the doubled expansion. -/
structure Scores (d j l : ℕ) (b δ e u : ℝ) (B : Finset I) (mate : A → A)
    (F : Finset I → ℝ) (g : A → Finset I → ℝ) : Prop where
  size : B.card = 2 * l
  bound : ∀ S, F S ≤ 2 * ceilingAt d j l δ
  near : ∀ S, F S ≤ F B + 2 * e
  empty : ∀ a, -u ≤ g a ∅
  large : ∀ a S, d < S.card → g a S ≤ 0
  cut : ∀ a S, g a S + F B ≤ g a (S ∩ B) + F (S ∪ B) + u
  split : ∀ a S T, g a S + g (mate a) T + b * (S ∩ T).card ≤ F (S ∪ T) + 2 * u
  mixed : ∀ a S T, Disjoint S T → F S + g (mate a) T ≤ F (S ∪ T) + 2 * u

variable {d j l : ℕ} {b δ e u : ℝ} {B : Finset I} {mate : A → A}
  {F : Finset I → ℝ} {g : A → Finset I → ℝ}

lemma earlier_level {j' l' : ℕ} (hj : j' < j) (hl : l' ≤ d) :
    Earlier d j l j' l' := by
  have h := Nat.mul_le_mul_right (d + 1) hj
  rw [Nat.succ_mul] at h
  exact ⟨hl, by omega⟩

omit [DecidableEq I] in
lemma peak_reset (hδ : 0 < δ) (hu : 0 ≤ u) (he : u ≤ e) (hed : e ≤ δ)
    (f : Finset I → ℝ) (h0 : -u ≤ f ∅) (hs : ∀ S : Finset I, d < S.card → f S ≤ 0)
    (low : ∀ S, f S < ((j : ℝ) - 1) * δ) :
    ∃ S : Finset I, Earlier d j l (j - 1) S.card ∧ NearPeak d (j - 1) δ e f S := by
  have hj : 0 < j := by
    by_contra! h
    have := low ∅
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at this
    linarith
  have cap (S T : Finset I) : f T ≤ ceilingAt d (j - 1) S.card δ := by
    have ht := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := d - S.card)) hδ.le
    unfold ceilingAt
    rw [Nat.cast_sub hj, Nat.cast_one]
    linarith [low T]
  let := Fintype.ofFinite I
  obtain ⟨S, _, hmax⟩ := univ.exists_max_image f univ_nonempty
  by_cases hS : S.card ≤ d
  · exact ⟨S, earlier_level (by omega) hS, fun T =>
      ⟨cap S T, (hmax T (mem_univ _)).trans (le_add_of_nonneg_right (hu.trans he))⟩⟩
  exact ⟨∅, earlier_level (by omega) (by simp), fun T =>
    ⟨cap ∅ T, (hmax T (mem_univ _)).trans ((hs S (by omega)).trans (by linarith))⟩⟩

/-- A failed descent forces equal parts. Each selected block controls its slot
up to the new error and accounts for all but half a positional charge. -/
theorem peak_or_partition (h : Scores d j l b δ e u B mate F g)
    (hl : l ≤ d) (hδ : 0 < δ) (hb : 16 * (4 : ℝ) ^ d * δ ≤ b)
    (hu : 0 ≤ u) (he : 0 ≤ e) (hed : 2 * e + u ≤ δ) :
    (∃ a j', ∃ S : Finset I, Earlier d j l j' S.card ∧ NearPeak d j' δ (2 * e + u) (g a) S) ∨
    ∃ S : A → Finset I, ∀ a, (S a).card = l ∧ Disjoint (S a) (S (mate a)) ∧
      S a ∪ S (mate a) = B ∧ (∀ T, g a T ≤ g a (S a) + (2 * e + u)) ∧
      F (S a) ≤ g a (S a) + b / 2 := by
  classical
  let f := ((j : ℝ) - 1) * δ
  let t := 4 ^ (d - l) * δ
  have ht : δ ≤ t := le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))
  have ht' : 16 * t ≤ b := by
    unfold t
    rw [← mul_assoc]
    refine le_trans ?_ hb
    gcongr
    · norm_num
    · omega
  apply or_iff_not_imp_left.mpr
  intro fixed
  have high (a : A) : ∃ S, f ≤ g a S := by
    by_contra! low
    obtain ⟨S, hS⟩ := peak_reset (l := l) hδ hu (by linarith) hed
      (g a) (h.empty a) (h.large a) low
    exact fixed ⟨a, j - 1, S, hS⟩
  choose S hS top using fun a => B.powerset.exists_max_image (g a) (powerset_nonempty _)
  have sub (a) := mem_powerset.mp (hS a)
  have near (a U) : g a U ≤ g a (S a) + (2 * e + u) := by
    have hm := top a (U ∩ B) (mem_powerset.mpr inter_subset_right)
    linarith only [hm, h.cut a U, h.near (U ∪ B)]
  have lo (a) : f ≤ g a (S a) + (2 * e + u) := by
    obtain ⟨U, hU⟩ := high a
    exact hU.trans (near a U)
  have bound (U) : F U ≤ 2 * (f + t) := h.bound U
  have big (a) : l ≤ (S a).card := by
    by_contra! small
    apply fixed
    refine ⟨a, j, S a, ⟨by omega, by omega⟩, fun U => ⟨?_, near a U⟩⟩
    obtain ⟨V, hV⟩ := high (mate a)
    have hpow : 4 * t ≤ 4 ^ (d - (S a).card) * δ := by
      unfold t
      rw [← mul_assoc, ← pow_succ']
      gcongr
      · norm_num
      · omega
    change g a U ≤ f + _
    have hn := mul_nonneg (show 0 ≤ b by linarith) (Nat.cast_nonneg (α := ℝ) (U ∩ V).card)
    linarith only [h.split a U V, hn, bound (U ∪ V), hV, hpow, ht, hed, he]
  refine ⟨S, fun a => ?_⟩
  have hd : Disjoint (S a) (S (mate a)) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra ne
    have hone : (1 : ℝ) ≤ (S a ∩ S (mate a)).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have hb' := le_mul_of_one_le_right (show 0 ≤ b by linarith) hone
    linarith only [hb', h.split a (S a) (S (mate a)), bound (S a ∪ S (mate a)),
      lo a, lo (mate a), ht', ht, hδ, he, hed]
  have hs := union_subset (sub a) (sub (mate a))
  have hc := card_le_card hs
  have eq := card_union_of_disjoint hd
  have size := h.size
  have x := big a
  have y := big (mate a)
  refine ⟨by omega, hd, eq_of_subset_of_card_le hs (by omega), near a, ?_⟩
  linarith only [h.mixed a _ _ hd, bound (S a ∪ S (mate a)), lo a, lo (mate a),
    ht', ht, hed, he, hδ]

end
end Konyagin
