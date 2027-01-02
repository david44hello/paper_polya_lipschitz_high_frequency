-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryOscillation
public import DrumProof.LayerPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Boundary
open Set MeasureTheory Real Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- The slab rate is integrable for any coefficients and any anchor height. -/
theorem boundary_slab_cost_integrableOn {d : ℕ} {F : Set (E d)} {e : E d}
    (hF : IsOpen F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    (t B ε p x y H W : ℝ) (n : ℕ) :
    IntegrableOn (fun z => W*vol (sectionAt F f z) + B*vol (sectionAt F f z ∆ sectionAt F f t) -
      ε*p/2*n + H) (Ioc x y) := by
  have hv : Integrable (fun z => vol (sectionAt F f z)) := by
    have hm := hF.measurableSet.preimage f.continuous_point.measurable
    have hf := (f.measure_preserving he).measure_preimage hF.measurableSet.nullMeasurableSet
    exact Measure.integrable_measure_prodMk_left hm (hf.trans_ne hb.measure_lt_top.ne)
  have hd := (section_symmDiff_integrableOn hF hb he f t x y).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hc (c : ℝ) : IntegrableOn (fun _ => c) (Ioc x y) := integrableOn_const (by simp)
  exact ((((hv.const_mul W).integrableOn.add (hd.const_mul B)).sub (hc (ε*p/2*n))).add (hc H))

/-- Half the per-center gain pays for the anchor volume after packing.
The slab length lets the other half absorb the fixed cost of the centers. -/
theorem boundary_slab_cost {d : ℕ} (hm : 1 ≤ d-1) {F : Set (E d)} {e : E d}
    (hF : IsOpen F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    (t : ℝ) {w r δ ε p x y : ℝ} (H W : ℝ) {n : ℕ}
    (hw : 0 < w) (hr : 0 < r) (hε : 0 < ε) (hp : 0 < p) (hlen : 16 ≤ p*(y-x))
    (hpack : vol (sectionAt F f t) - 2*δ ≤ 4*(r/w)*n*(packVolume (d-1)*(8*w)^(d-1))) :
    let K := sectionAt F f t
    let A := ε*p/4/(4*(r/w)*(packVolume (d-1)*(8*w)^(d-1)))
    let B := 100*ε/(packVolume (d-1)*(w/8)^(d-1))
    (∫ z in Ioc x y, W*vol (sectionAt F f z) + B*vol (sectionAt F f z ∆ K) - ε*p/2*n + H) +
      4*ε*n ≤ ∫ z in Ioc x y, W*vol (sectionAt F f z) + B*vol (sectionAt F f z ∆ K) -
        A*vol K + (2*A*δ+H) := by
  intro K A B
  have hxy : x ≤ y := by nlinarith only [hp,hlen]
  have hball : 0 < packVolume (d-1)*(8*w)^(d-1) := by
    rw [← pack_volume hm 0 (by positivity : 0 < 8*w)]
    exact ENNReal.toReal_pos (measure_ball_pos (μ := volume) _ (by positivity)).ne'
      measure_ball_lt_top.ne
  have hD : 0 < 4*(r/w)*(packVolume (d-1)*(8*w)^(d-1)) := mul_pos (by positivity) hball
  have hA : 0 < A := div_pos (by positivity) hD
  have hgain : A*(vol K - 2*δ) ≤ ε*p/4*n := by
    refine (mul_le_mul_of_nonneg_left hpack hA.le).trans_eq ?_
    unfold A
    rw [mul_right_comm _ (n : ℝ),← mul_assoc,div_mul_cancel₀ _ hD.ne']
  let c := ε*p/2*n - A*(vol K - 2*δ)
  have hc : 4*ε*n ≤ (y-x)*c := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left hgain (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_right hlen (show 0 ≤ ε*n by positivity)]
  let g := fun z => W*vol (sectionAt F f z) + B*vol (sectionAt F f z ∆ K) - ε*p/2*n + H
  have hi : IntegrableOn g (Ioc x y) :=
    boundary_slab_cost_integrableOn hF hb f he t B ε p x y H W n
  have hi' : IntegrableOn (fun _ => c) (Ioc x y) := integrableOn_const (by simp)
  calc
    _ ≤ (∫ z in Ioc x y, g z) + (y-x)*c := add_le_add le_rfl hc
    _ = ∫ z in Ioc x y, g z + c := by
      rw [integral_add hi hi',setIntegral_const,volume_real_Ioc_of_le hxy,smul_eq_mul]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z _
      unfold g c
      ring

end DrumProof.Grid.Frequency.Boundary
