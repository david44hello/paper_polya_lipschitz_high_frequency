-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughApprox
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

variable {A : Operator m}

private theorem output_signal (hS : MeasurableSet S) {v : sectionSpace hS}
    {g : RealSpace m} (hg : Signal v.val g)
    (ha : ∀ u, fourierEmbedding m (A u) = root m (fourierEmbedding m u))
    {D : Set (E m)} (hd : MeasurableSet D) :
    output hd ((sectionMetric hS).J v) = mask hd (A g) := by
  have hA : hemisphere m ((sectionMetric hS).J v) = fourierEmbedding m (A g) :=
    ((ha g).trans (signal_root (v := v) hg)).symm
  rw [output,hA]
  congr 1
  apply ext_inner_right ℝ
  intro u
  exact (ContinuousLinearMap.adjoint_inner_left
    (fourierEmbedding m).toContinuousLinearMap u (fourierEmbedding m (A g))).trans
      ((fourierEmbedding m).inner_map_map _ _)

theorem move_mass (hs : 0 < s) (hu : s ≤ 1) (hsmall : s ≤ t/64)
    (ht : 0 < t) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hK : MeasurableSet K) (hD : MeasurableSet D)
    (hS : MeasurableSet S) (hks : K ⊆ S)
    {g g' : RealSpace m} {W : ℝ} (hw : ‖g‖ ≤ W)
    (hw' : ‖g'‖ ≤ (1+s)*W) (he : ‖A g - A g'‖ ≤ 2*s*W)
    (ha : ∀ g, ‖A g‖ ≤ ‖g‖)
    (hb : Local.upperEnergy g' ≤ Local.upperEnergy g + (2*s+s^2)*W^2)
    (h : massOn (hK.compl.diff hD) (A g') +
      c*massOn ((tube_measurable K (3*w)).diff hD) (A g') ≤
        Local.upperEnergy g' + t/16*‖g'‖^2) :
    massOn (hS.compl.diff hD) (A g) +
      c*massOn ((tube_measurable K (3*w)).diff hD) (A g) ≤
        Local.upperEnergy g + t/2*W^2 := by
  have hW := (norm_nonneg _).trans hw
  have h₁ := mass_change (hK.compl.diff hD) hs hu ((ha _).trans hw) ((ha _).trans hw') he
  have h₂ := mass_change ((tube_measurable K (3*w)).diff hD)
    hs hu ((ha _).trans hw) ((ha _).trans hw') he
  have h₃ : massOn (hS.compl.diff hD) (A g) ≤ massOn (hK.compl.diff hD) (A g) :=
    mask_sq_mono _ _ _ (fun _ hx => ⟨fun h' => hx.1 (hks h'),hx.2⟩)
  have h₄ : ‖g'‖ ≤ 2*W := hw'.trans (mul_le_mul_of_nonneg_right (by linarith) hW)
  have h₅ : 2*s + s^2 + 2*(6*s) ≤ t/4 := by nlinarith only [hs,hu,hsmall]
  linarith only [h₃,h₁,mul_le_mul_of_nonneg_left h₂ hc,
    mul_le_of_le_one_left (show 0 ≤ 6*s*W^2 by positivity) hc',h,hb,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₄ 2) ht.le,
    mul_le_mul_of_nonneg_right h₅ (sq_nonneg W)]

theorem wall_le (ht : 0 < t) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hD : MeasurableSet D) {v : sectionSpace hS}
    {g : RealSpace m} (hg : Signal v.val g)
    (he : Local.upperEnergy g = multiplier high v.val)
    (ha : ∀ u, fourierEmbedding m (A u) = root m (fourierEmbedding m u))
    (hbad : ‖(sectionMetric hD).Q (hemisphere m ((sectionMetric hS).J v))‖^2 ≤
      t/4*wallControl (1/4) 0 v^2)
    (h : massOn (hS.compl.diff hD) (A g) +
      c*massOn ((tube_measurable K (3*w)).diff hD) (A g) ≤
        Local.upperEnergy g + t/2*wallControl (1/4) (volume.restrict (S \ K)) v^2) :
    wallForm 0 (1/4) (volume.restrict (S \ K)) v ≤ ‖rawOperator hS v‖^2 -
      c*‖output (tube_measurable K (3*w)) ((sectionMetric hS).J v)‖^2 +
        t*wallControl (1/4) (volume.restrict (S \ K)) v^2 := by
  have hh := Flat.discard hD hS (tube_measurable K (3*w)) ((sectionMetric hS).J v) hc hc'
  have hid := exterior_identity hS hf v
  rw [output_signal hS hg ha (hS.compl.diff hD),
    output_signal hS hg ha ((tube_measurable K (3*w)).diff hD),output_eq hD] at hh
  have hp := wall_penalty_nonneg (by norm_num : (0:ℝ) ≤ 1/4)
    (volume.restrict (S \ K)) v.val
  have hq : wallControl (1/4) 0 v^2 ≤ wallControl (1/4) (volume.restrict (S \ K)) v^2 := by
    rw [wall_control_sq (by norm_num),wall_control_sq (by norm_num)]
    simpa [wallPenalty] using hp
  rw [wallForm,sub_zero,one_mul]
  rw [he,massOn,massOn] at h
  change ‖((sectionMetric hD).Q (hemisphere m ((sectionMetric hS).J v))).val‖^2 ≤ _ at hbad
  linarith only [h,hid,hh,hbad,hp,mul_le_mul_of_nonneg_left hq ht.le]

end Rough

end DrumProof.Grid.Frequency
