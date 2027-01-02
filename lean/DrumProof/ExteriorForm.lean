-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.UpperMetric
public import DrumProof.SpectralTail
public import DrumProof.Oscillation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.Compression
open scoped InnerProductSpace
variable {D H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] (p : Compression D H)

def exterior : H →ₗ[ℝ] H := p.free - p.J.comp (p.Q.comp p.free)

theorem exterior_sq (x : H) :
    ‖p.exterior x‖^2 = ‖p.free x‖^2 - ‖p.Q (p.free x)‖^2 := by
  change ‖p.free x - p.J (p.Q (p.free x))‖^2 = _
  rw [norm_sub_sq_real,← p.adj,p.norm_ext,real_inner_self_eq_norm_sq]
  ring

theorem exterior_le (x : H) : ‖p.exterior x‖^2 ≤ ‖p.R x‖^2 := by
  rw [p.exterior_sq]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (p.contract _) 2)

end DrumProof.Barrier.Compression

namespace DrumProof.Grid.Frequency
open Filter Set MeasureTheory Real Projection Phase
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S Z : Set (E m)} {hS : MeasurableSet S} {γ s : ℝ}

def outside (hS : MeasurableSet S) :=
  (sectionMetric hS).exterior.comp (fourierEmbedding m).toLinearMap

theorem free_ae (x : FourierSpace m) :
    ∀ᵐ ξ, (sectionMetric hS).free x ξ = f (kin ξ) • x ξ := by
  filter_upwards [root_ae x,root_ae (root m x)] with ξ h h'
  change root m (root m x) ξ = _
  rw [h',h,smul_smul,← sq,symbol_sq]

theorem free_sq (v : sectionSpace hS) (hi : Integrable v.val) :
    ‖(sectionMetric hS).free ((sectionMetric hS).J v)‖^2 = multiplier square v.val := by
  let F := fun ξ : E m => square (kin ξ) * ‖𝓕 (toC v.val) ξ‖^2
  have he : (fun ξ => square (‖ξ‖^2) * ‖amplitude v.val ξ‖^2) =
      fun ξ => ((2*π)^m)⁻¹ * F ((2*π)⁻¹ • ξ) := by
    funext ξ
    unfold F
    rw [amplitude_norm,kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm]
  unfold multiplier
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity),
    smul_eq_mul,← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]
  rw [← norm_integral]
  apply integral_congr_ae
  filter_upwards [free_ae (hS := hS) ((sectionMetric hS).J v),embedding_ae _ hi] with ξ h h'
  rw [h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact congrArg (fun z => square (kin ξ)*‖z‖^2) h'

/-- The restriction to the exterior is a residual in the ambient Fourier
Hilbert space. No boundary-null assumption on the open section is needed. -/
theorem exterior_gap (hf : volume S ≠ ⊤) (hg : 0 ≤ γ) (hg' : γ ≤ 1/2)
    (Z : Set (E m)) (hs : 0 < s) (hs' : s ≤ 1) {v : sectionSpace hS} (hv : v ∈ core hS) :
    sectionForm γ Z v - ‖rawOperator hS v‖^2 - s*⟪rawOperator hS v,v⟫_ℝ ≤
      ‖outside hS v.val‖^2 - s/2 * control γ Z v^2 := by
  have hi := section_integrable hS hf v
  have he : ‖outside hS v.val‖^2 = multiplier square v.val - ‖rawOperator hS v‖^2 := by
    change ‖(sectionMetric hS).exterior ((sectionMetric hS).J v)‖^2 = _
    rw [Barrier.Compression.exterior_sq,free_sq v hi]
    rfl
  have hp : ⟪rawOperator hS v,v⟫_ℝ = multiplier f v.val :=
    compress_form (sectionSpace hS).subtypeₗᵢ v hi
  have hb := (core_profile hv hg hg' Z).2.2 (s/2) (by positivity) (by linarith)
  rw [← hp] at hb
  rw [he]
  change sectionForm γ Z v - multiplier square v.val - s/2 * ⟪rawOperator hS v,v⟫_ℝ ≤
    -(s/2)*control γ Z v^2 at hb
  linarith only [hb,mul_nonneg hs.le (raw_positive v)]

end DrumProof.Grid.Frequency
