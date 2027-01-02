-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomVertical
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace symmDiff

set_option autoImplicit false

/-- In the enlarged coordinates, the mass in the open window bounds the
transverse volume where the central section and a nearby section differ. -/
theorem Vertical.scale {d : ℕ} {e p : E d} (he : ‖e‖ = 1) (f : Frame e)
    {U : Set (E d)} {μ : Measure (E d)} (h : Vertical U f μ (chart f he p).1)
    {R k s : ℝ} (hr : 0 < R) (hk : 0 < k) (hs : 0 < s) (hs' : s ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioo (-s) s),
      vol (ball (0 : E (d-1)) R ∩
        (sectionAt (enlarged U p k) f 0 ∆ sectionAt (enlarged U p k) f t)) ≤
        scaledMass μ p k (innerWindow e (R+1) s) := by
  let x := (chart f he p).1
  let y := (chart f he p).2
  have hp : f.point (x,y) = p := chart_point f he p
  let A := {z : E (d-1) | ‖k • (z-y)‖ < R}
  let I := {r : ℝ | |k*(r-x)| < s}
  let O := pulled p k (innerWindow e (R+1) s)
  have ha : Drum A := by
    have heq : A = ball y (R/k) := by
      ext z
      simp only [A,mem_ofPred_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hk,
        mem_ball,dist_eq_norm,lt_div_iff₀' hk]
    rw [heq]
    exact ⟨isOpen_ball,nonempty_ball.mpr (div_pos hr hk),measure_ball_lt_top.ne⟩
  have hi : IsOpen I ∧ Convex ℝ I := by
    have heq : I = ball x (s/k) := by
      ext r
      simp only [I,mem_ofPred_eq,abs_mul,abs_of_pos hk,mem_ball,Real.dist_eq,lt_div_iff₀' hk]
    rw [heq]
    exact ⟨isOpen_ball,convex_ball _ _⟩
  have ho : IsOpen O := by
    exact (isOpen_lt (show Continuous (fun z => ‖k • (z-p)‖) by fun_prop) continuous_const).inter
      (isOpen_lt (show Continuous (fun z => |⟪k • (z-p),e⟫_ℝ|) by fun_prop) continuous_const)
  have hsub : ∀ z ∈ A, ∀ r ∈ I, f.point (r,z) ∈ O := by
    intro z hz r hri
    have hpt : k • (f.point (r,z) - p) = (k*(r-x)) • e + f.trans (k • (z-y)) := by
      rw [← hp]
      change k • (r • e + f.trans z - (x • e + f.trans y)) = _
      rw [add_sub_add_comm,← sub_smul,← map_sub,smul_add,smul_smul,map_smul]
    change k • (f.point (r,z) - p) ∈ innerWindow e (R+1) s
    rw [hpt]
    constructor
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul,Real.norm_eq_abs,he,mul_one,f.trans.norm_map,add_comm]
      exact add_lt_add hz (lt_of_lt_of_le hri hs')
    · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,
        mul_one,f.orthogonal,add_zero]
      exact hri
  have hadd := (measurePreserving_add_left volume x).quasiMeasurePreserving
  have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hk.ne')
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (hmul.ae (hadd.ae h))]
    with t ht hbound
  have hx : x ∈ I := by simpa [I] using hs
  have ht' : x + k⁻¹*t ∈ I := by
    simpa only [I,mem_ofPred_eq,add_sub_cancel_left,mul_inv_cancel_left₀ hk.ne'] using
      (abs_lt.mpr ht : |t| < s)
  have hb := hbound A I O ha.1 ha.2.2 hi.1 hi.2 hx ht' ho hsub
  let B := A ∩ (sectionAt U f x ∆ sectionAt U f (x + k⁻¹*t))
  have hsec (u : ℝ) (z : E (d-1)) :
      z ∈ sectionAt (enlarged U p k) f u ↔ y + k⁻¹ • z ∈ sectionAt U f (x + k⁻¹*u) := by
    change p + k⁻¹ • f.point (u,z) ∈ U ↔ f.point (x + k⁻¹*u,y + k⁻¹ • z) ∈ U
    rw [← hp]
    simp only [Frame.point,smul_add,smul_smul,add_smul,map_add,map_smul,add_add_add_comm]
  have heq : ball (0 : E (d-1)) R ∩
      (sectionAt (enlarged U p k) f 0 ∆ sectionAt (enlarged U p k) f t) =
      shift (dilateSet k B) (-(k • y)) := by
    ext z
    have hz : k⁻¹ • (z + k • y) = y + k⁻¹ • z := by
      rw [smul_add,inv_smul_smul₀ hk.ne',add_comm]
    simp only [shift_preimage,mem_preimage,neg_neg,dilateSet,B,A,mem_ofPred_eq,hz,
      mem_inter_iff,mem_ball_zero_iff,mem_symmDiff,hsec,mul_zero,add_zero,
      add_sub_cancel_left,smul_inv_smul₀ hk.ne']
  rw [heq,vol,measure_shift]
  exact (vol_dilateSet hk B).trans_le (mul_le_mul_of_nonneg_left hb (pow_pos hk _).le)

end DrumProof.Grid.Frequency.Geom
