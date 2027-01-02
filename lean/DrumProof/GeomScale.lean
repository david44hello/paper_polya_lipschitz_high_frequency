-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
public import DrumProof.GeomPush
public import DrumProof.GeomFailures
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}

variable {ν : ℝ → Measure (E (d-1))}

def scale (m : ℕ) (k L : ℝ) (p : ℝ → ℝ) (x : ℝ) :=
  k^(m-1) * p ((k*L)⁻¹ * x)

theorem scale_int (m : ℕ) (hm : 1 ≤ m) (hk : 0 < k) (hl : 0 < L)
    {p : ℝ → ℝ} (hp : Integrable p) :
    Integrable (scale m k L p) ∧ (∫ x, scale m k L p x) = L*k^m*(∫ x, p x) := by
  have hkl := mul_pos hk hl
  have hi := (integrable_comp_smul_iff (volume : Measure ℝ) p (inv_ne_zero hkl.ne')).mpr hp
  refine ⟨hi.const_mul _,?_⟩
  unfold scale
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℝ) p hkl.le
  rw [Module.finrank_self,pow_one,smul_eq_mul] at h
  rw [integral_const_mul,show (∫ x : ℝ, p ((k*L)⁻¹ * x)) = k*L*(∫ x, p x) from h]
  conv_rhs => rw [← Nat.sub_add_cancel hm,pow_succ]
  ring

/-- Convert the error fraction in the original coordinates into the
two measures used by the packet estimate. All stretch factors cancel. -/
theorem Slices.scaled (hd : 2 ≤ d) (hU : Drum U) (he : ‖e‖ = 1)
    (h : Slices U f C ν) (hk : 0 < k) (hl : 0 < L) {δ : ℝ}
    (hi : Integrable (portion ν (failures U f R a k)))
    (hb : (∫ x, portion ν (failures U f R a k) x) ≤ δ*crossArea U e) :
    Typical (dilateSet k (stretch U e L)) f C R a (areaScale U e L k)
      (δ * areaScale U e L k) := by
  have hm : 1 ≤ d-1 := by omega
  obtain ⟨hp,hp'⟩ := scale_int (d-1) hm hk hl h.total
  obtain ⟨hr,hr'⟩ := scale_int (d-1) hm hk hl hi
  refine ⟨_,_,hp,hr,hp'.trans (by rw [h.mass]; rfl),hr'.trans_le ?_,?_⟩
  · unfold areaScale
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ L*k^(d-1) by positivity)]
  have ht := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (mul_pos hk hl).ne')
  have hF := (stretched_drum hU he hl).dilate hk
  filter_upwards [ht.tendsto_ae.eventually h.bounded,ae_finite hF he f] with x hx hfin
  refine ⟨hfin,?_⟩
  rw [section_scale he f hk hl]
  let y := (k*L)⁻¹ * x
  let _ := h.finite y
  obtain ⟨μ,hμ,hb',hscale⟩ := push hm (F := sectionAt U f y) (μ := ν y) hx hk
  refine ⟨μ,hμ,hb',?_,?_⟩
  · rw [hscale univ MeasurableSet.univ,preimage_univ]
    rfl
  · rw [hscale _ (slice_failures (Slice.open_section hU.1 f y) R a hk)]
    rfl

end Geom

end DrumProof.Grid.Frequency
