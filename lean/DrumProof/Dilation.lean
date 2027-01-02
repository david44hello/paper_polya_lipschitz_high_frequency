-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxisBalance
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d} {L : ℝ}

def dilation (e : E d) (L : ℝ) : E d →ₗ[ℝ] E d where
  toFun x := x + ((L - 1) * ⟪x,e⟫_ℝ) • e
  map_add' x y := by rw [inner_add_left,mul_add,add_smul,add_add_add_comm]
  map_smul' t x := by
    simp only [RingHom.id_apply,real_inner_smul_left,smul_add,smul_smul]
    rw [mul_left_comm]

theorem dilation_apply (e x : E d) (L : ℝ) :
    dilation e L x = x + ((L-1)*⟪x,e⟫_ℝ) • e := rfl

theorem dilation_axis (he : ‖e‖ = 1) (L : ℝ) (t : ℝ) :
    dilation e L (t • e) = (L*t) • e := by
  rw [dilation_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, he, ← add_smul]
  congr 1
  ring

theorem dilation_orthogonal {x : E d} (h : ⟪x,e⟫_ℝ = 0) (L : ℝ) :
    dilation e L x = x := by simp [dilation_apply,h]

theorem dilation_det (he : ‖e‖ = 1) (L : ℝ) : LinearMap.det (dilation e L) = L := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let u := fun i => (L-1) * e i
  let v := fun i => e i
  have hmat : LinearMap.toMatrix b b (dilation e L) =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    unfold b
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    simp [dilation_apply, EuclideanSpace.inner_single_left, Matrix.mul_apply,
      Matrix.one_apply, u, v, mul_assoc, mul_left_comm, mul_comm]
  rw [← LinearMap.det_toMatrix b,hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hsq : ∑ i, e i * e i = 1 := by
    simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,he,sq] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_right e
  change 1 + ∑ i, e i * ((L-1) * e i) = L
  simp_rw [mul_left_comm (e _) (L-1)]
  rw [← Finset.mul_sum,hsq]
  ring

theorem measure_stretch (U : Set (E d)) (he : ‖e‖ = 1) (hL : 0 < L) :
    volume (stretch U e L) = ENNReal.ofReal L * volume U := by
  change volume (dilation e L '' U) = _
  rw [Measure.addHaar_image_linearMap, dilation_det he, abs_of_pos hL]

theorem stretched_volume (U : Set (E d)) (he : ‖e‖ = 1) (hL : 0 < L) :
    vol (stretch U e L) = L * vol U := by
  rw [vol,measure_stretch U he hL,ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
  rfl

theorem stretched_drum (hU : Drum U) (he : ‖e‖ = 1) (hL : 0 < L) : Drum (stretch U e L) := by
  let T := ((dilation e L).equivOfDetNeZero (by rw [dilation_det he]; exact hL.ne')).toContinuousLinearEquiv
  refine ⟨T.isOpenMap U hU.1,hU.2.1.image T,?_⟩
  rw [measure_stretch U he hL]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.2.2

theorem change_stretch (U : Set (E d)) (he : ‖e‖ = 1) (hL : 0 < L) (v : E d) :
    change (stretch U e L) (dilation e L v) = L * change U v := by
  let T := dilation e L
  have hi : Function.Injective T :=
    (T.equivOfDetNeZero (by rw [show T = dilation e L from rfl, dilation_det he]; exact hL.ne')).injective
  have hx : shift (T '' U) (T v) = T '' (shift U v) := by
    rw [shift,shift,image_image,image_image]
    simp only [map_add]
  change vol (symmDiff (T '' U) (shift (T '' U) (T v))) = _
  rw [hx, ← Set.image_symmDiff hi]
  exact stretched_volume _ he hL

theorem stretched_moduli (hU : Drum U) (he : ‖e‖ = 1) (hL : 0 < L) {h : ℝ} (hh : 0 < h) :
    axial (stretch U e L) e h = L * axial U e (h / L) ∧
    transverse (stretch U e L) e h = L * transverse U e h := by
  have hf := (stretched_drum hU he hL).2.2
  have hr : 0 ≤ h/L := by positivity
  constructor
  · apply le_antisymm
    · refine csSup_le ⟨_,0,by simpa using hh.le,rfl⟩ ?_
      rintro _ ⟨t,ht,rfl⟩
      have hu := change_stretch U he hL ((t/L) • e)
      rw [dilation_axis he, mul_div_cancel₀ _ hL.ne'] at hu
      rw [hu]
      refine mul_le_mul_of_nonneg_left (le_csSup (axial_bound hU.2.2 e _) ⟨t/L,?_,rfl⟩) hL.le
      rw [abs_div,abs_of_pos hL]
      gcongr
    · rw [← le_div_iff₀' hL]
      refine csSup_le ⟨_,0,by simpa using hr,rfl⟩ ?_
      rintro _ ⟨t,ht,rfl⟩
      rw [le_div_iff₀' hL, ← change_stretch U he hL, dilation_axis he]
      refine le_csSup (axial_bound hf e _) ⟨L*t,?_,rfl⟩
      rw [abs_mul,abs_of_pos hL]
      exact (le_div_iff₀' hL).mp ht
  · apply le_antisymm
    · refine csSup_le ⟨_,0,by simp,by simpa using hh.le,rfl⟩ ?_
      rintro _ ⟨q,hq,hn,rfl⟩
      have hu := change_stretch U he hL q
      rw [dilation_orthogonal hq] at hu
      rw [hu]
      exact mul_le_mul_of_nonneg_left (le_csSup (transverse_bound hU.2.2 e h)
        ⟨q,hq,hn,rfl⟩) hL.le
    · rw [← le_div_iff₀' hL]
      refine csSup_le ⟨_,0,by simp,by simpa using hh.le,rfl⟩ ?_
      rintro _ ⟨q,hq,hn,rfl⟩
      rw [le_div_iff₀' hL, ← change_stretch U he hL, dilation_orthogonal hq]
      exact le_csSup (transverse_bound hf e h) ⟨q,hq,hn,rfl⟩

/-- The classical BV bound in the transverse plane, in terms of distributional variation. -/
def TransverseBV (d : ℕ) : Prop :=
  ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 → BddAbove (crossFluxes U e) →
    ∀ h : ℝ, 0 < h → transverse U e h ≤ h * crossArea U e

theorem axis_geometry (hd : 1 ≤ d) (hbv : TransverseBV d) : AxisGeometry d := by
  intro U hU e he ha L hL
  refine ⟨stretched_drum hU he hL,?_⟩
  intro k hk
  have hp : 0 < 1/k := by positivity
  obtain ⟨hv,hw⟩ := stretched_moduli hU he hL hp
  rw [hv,hw,div_div]
  constructor
  · unfold modScale
    ring
  · have hh := hbv U hU e he ha _ hp
    calc
      _ ≤ k^d * (L * (1/k * crossArea U e)) := by gcongr
      _ = areaScale U e L k := by
        have heq : k^d = k^(d-1)*k := by rw [← pow_succ,Nat.sub_add_cancel hd]
        rw [heq,areaScale]
        field_simp

end DrumProof
