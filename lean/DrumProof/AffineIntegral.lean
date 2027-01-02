-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.ChannelPencil
public import DrumProof.AffinePath
public import DrumProof.QuadraticCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module MeasureTheory

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : MetricForm X) {Q : X → ℝ} {ι : Type} [Fintype ι] (p : Pencil Q (diag A.form) ι)

omit [FiniteDimensional ℝ X] in
/-- A quadratic form restricted to an affine path is continuous. -/
theorem integrated_action_continuous {P : X → ℝ} (hp : QuadraticOn P) (l s : ℝ) (x y : X) :
    Continuous (fun t => P (Grid.Frequency.interpolate l s t x y)) := by
  obtain ⟨B,_,hb⟩ := hp
  simp only [hb,Grid.Frequency.interpolate,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  fun_prop

omit [FiniteDimensional ℝ X] in
/-- Integrate the action density on the affine segment from x to y. -/
theorem integral_intervalAction {K P : X → ℝ} (hk : QuadraticOn K) (hp : QuadraticOn P)
    {l s : ℝ} (h : l < s) (x y : X) :
    (∫ t in Set.Ioc l s, K (Grid.Frequency.slopeVec l s x y) -
      P (Grid.Frequency.interpolate l s t x y)) = intervalAction K P (s-l) x y := by
  have hn := (sub_pos.mpr h).ne'
  let u (t : ℝ) := (t-l)/(s-l)
  let k := K (Grid.Frequency.slopeVec l s x y)
  let b := P (x+y) - P x - P y
  have he (t : ℝ) : P (Grid.Frequency.interpolate l s t x y) =
      (1-u t)^2 * P x + (1-u t) * u t * b + (u t)^2 * P y := by
    have ha : (s-t)/(s-l) = 1-u t := by
      unfold u
      field_simp
      ring
    obtain ⟨B,_,hb⟩ := hp
    rw [Grid.Frequency.interpolate,ha]
    change P ((1-u t) • x + u t • y) = _
    simp only [b,hb,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  let F (z : ℝ) := (k-P x)*z + (2*P x-b)*z^2/2 + (b-P x-P y)*z^3/3
  have hf (z : ℝ) : HasDerivAt F
      (k - ((1-z)^2 * P x + (1-z) * z * b + z^2 * P y)) z := by
    have hz := hasDerivAt_id' z
    convert ((hz.const_mul (k-P x)).add
      (((hz.fun_pow 2).const_mul (2*P x-b)).div_const 2)).add
      (((hz.fun_pow 3).const_mul (b-P x-P y)).div_const 3) using 1
    norm_num
    ring
  have hd (t : ℝ) (_ : t ∈ Set.uIcc l s) :
      HasDerivAt (fun r => (s-l)*F (u r))
        (k - P (Grid.Frequency.interpolate l s t x y)) t := by
    have hu : HasDerivAt u (1/(s-l)) t := ((hasDerivAt_id' t).sub_const l).div_const (s-l)
    rw [he]
    convert ((hf (u t)).comp t hu).const_mul (s-l) using 1
    · rfl
    · field_simp
  have hi : IntervalIntegrable (fun t => k - P (Grid.Frequency.interpolate l s t x y))
      volume l s :=
    (continuous_const.sub (integrated_action_continuous hp l s x y)).intervalIntegrable l s
  have hk' : (s-l)*k = K (y-x)/(s-l) := by
    obtain ⟨B,_,hb⟩ := hk
    simp only [k,Grid.Frequency.slopeVec,hb,map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp
  rw [← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,intervalAction,← hk']
  simp only [show u s = 1 from div_self hn,show u l = 0 by simp [u],F,b]
  ring

end DrumProof.Phase.Channel
