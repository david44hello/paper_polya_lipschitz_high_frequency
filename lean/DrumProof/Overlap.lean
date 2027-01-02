-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Band
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Overlap
variable {d : ℕ} {U : Set (E d)} {e : E d} {T k c C : ℝ}

def Dominates (U : Set (E d)) (e : E d) (T c C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ T → transverse U e h ≤ c / (2*C) * axial U e h

def beta (d : ℕ) (c : ℝ) := min (weyl d/2) (c * (1 - overlapLimit d)/2)

theorem beta_pos (hd : 2 ≤ d) (hc : 0 < c) : 0 < beta d c := by
  have hδ := (limit_bounds (show 1 ≤ d by omega)).2
  have h : 0 < 1 - overlapLimit d := by linarith
  exact lt_min (half_pos (weyl_pos d)) (half_pos (mul_pos hc h))

theorem dominates_of_area (hU : Drum U) (he : ‖e‖ = 1) (hT : 0 < T)
    (hc : 0 < c) (hC : 0 < C) (ha : BddAbove (crossFluxes U e))
    (hg : overlap U e T ≤ overlapLimit d * vol U)
    (hs : T * crossArea U e ≤ c * (1 - overlapLimit d) / (2*C) * vol U) :
    Dominates U e T c C := by
  intro h hh ht
  refine (transverse_bv d U hU e he ha h hh).trans ?_
  have hv := overlap_subdivision hU e hh ht hg
  calc
    _ ≤ c/(2*C) * ((1 - overlapLimit d) * vol U * h / T) := by
      rw [← mul_div_assoc,le_div_iff₀ hT]
      rw [show c * (1 - overlapLimit d) / (2*C) = c/(2*C) * (1-overlapLimit d) by ring] at hs
      linarith only [mul_le_mul_of_nonneg_right hs hh.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem low (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U)
    (he : ‖e‖ = 1) (hT : 0 < T) (hk : 0 < k) (hkt : k*T ≤ 1)
    (hg : overlap U e T ≤ overlapLimit d * vol U) :
    weyl d / 2 * vol U * k^d ≤ deficit U k := by
  have h := low_overlap hd hb hU hk hT hkt he
  have hp := heatDensity_pos (show 1 ≤ d by omega)
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ heatDensity d * k^d by positivity)
  have heq : heatDensity d * k^d * (overlapLimit d * vol U) = weyl d * vol U * k^d / 4 := by
    unfold overlapLimit
    field_simp
  unfold deficit
  linarith only [h,h₁,heq]

theorem high (hU : Drum U) (he : ‖e‖ = 1) (_hT : 0 < T)
    (hc : 0 < c) (hC : 0 < C) (hdir : DirectionalAt d c C)
    (hk : 0 < k) (hkt : 1 ≤ k*T)
    (hg : overlap U e T ≤ overlapLimit d * vol U) (hw : Dominates U e T c C) :
    c * (1 - overlapLimit d)/2 * vol U * k^d / (k*T) ≤ deficit U k := by
  have ht : 1/k ≤ T := (div_le_iff₀' hk).mpr hkt
  have hp : 0 < 1/k := by positivity
  have ha := overlap_subdivision hU e hp ht hg
  have hb := mul_le_mul_of_nonneg_left (hw _ hp ht) hC.le
  rw [← mul_assoc,show C * (c / (2*C)) = c/2 by field_simp] at hb
  apply le_trans _ (hdir U hU.1 hU.2.2 e he k hk)
  calc
    _ = k^d * (c/2 * ((1 - overlapLimit d) * vol U * (1/k) / T)) := by ring
    _ ≤ k^d * (c/2 * axial U e (1/k)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hb]) (by positivity)

theorem bound (hd : 2 ≤ d) (hb : BandInput d) (hc : 0 < c)
    (hC : 0 < C) (hdir : DirectionalAt d c C) (hU : Drum U)
    (he : ‖e‖ = 1) (hT : 0 < T)
    (hg : overlap U e T ≤ overlapLimit d * vol U) (hw : Dominates U e T c C)
    (hk : 0 < k) :
    beta d c * vol U * k^d / (1+k*T) ≤ deficit U k := by
  have hp := beta_pos hd hc
  have hv := hU.vol_pos
  have hn : 0 ≤ beta d c * vol U * k^d := by positivity
  rcases le_total (k*T) 1 with h|h
  · calc
      _ ≤ beta d c * vol U * k^d := div_le_self hn (by nlinarith)
      _ ≤ weyl d / 2 * vol U * k^d := by gcongr; exact min_le_left _ _
      _ ≤ _ := low hd hb hU he hT hk h hg
  · calc
      _ ≤ beta d c * vol U * k^d / (k*T) :=
        div_le_div_of_nonneg_left hn (by positivity) (by linarith)
      _ ≤ c * (1 - overlapLimit d) / 2 * vol U * k^d / (k*T) := by
        gcongr
        exact min_le_right _ _
      _ ≤ _ := high hU he hT hc hC hdir hk h hg hw

end Overlap

/-- Theorem B9.1. The second assertion gives the optional sufficient surface condition
when integrated transverse perimeter is expressed by its dual variation. -/
theorem theorem_B9_1 {d : ℕ} (hd : 2 ≤ d) (hb : BandInput d) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hdir : DirectionalAt d c C) :
    ∃ β : ℝ, 0 < β ∧ ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 →
    ∀ T : ℝ, 0 < T → overlap U e T ≤ overlapLimit d * vol U →
      (Overlap.Dominates U e T c C →
        ∀ k : ℝ, 0 < k → β * vol U * k^d / (1+k*T) ≤ deficit U k) ∧
      (BddAbove (crossFluxes U e) →
        T * crossArea U e ≤ c * (1 - overlapLimit d) / (2*C) * vol U →
        Overlap.Dominates U e T c C) := by
  refine ⟨Overlap.beta d c,Overlap.beta_pos hd hc,?_⟩
  intro U hU e he T hT hg
  exact ⟨fun hw _ hk => Overlap.bound hd hb hc hC hdir hU he hT hg hw hk,
    fun ha => Overlap.dominates_of_area hU he hT hc hC ha hg⟩

end DrumProof
