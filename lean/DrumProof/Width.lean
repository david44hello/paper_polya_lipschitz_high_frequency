-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Eccentric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

open ContinuousLinearMap
variable {d : ℕ} {U : Set (E d)}

def JohnInclusions (d : ℕ) : Prop :=
  ∀ U : Set (E d), Body U → ∃ (z : E d) (S : E d ≃L[ℝ] E d),
    {x | ‖S (x-z)‖ < 1} ⊆ U ∧ ∀ x ∈ U, ‖S (x-z)‖ < d

/-- In the coordinates of a given maximizing ellipsoid, openness makes
the outer inclusion strict. Convexity recovers the open inner inclusion
from the closed ellipsoid contained in the closure. -/
theorem john_maps (hd : 1 ≤ d) (ho : LongSlab.JohnOuter d) (hU : Body U)
    (z : E d) (T : E d ≃ₗ[ℝ] E d) (hT : MaxEllipsoid U z T) :
    ∃ S : E d ≃L[ℝ] E d, {x | ‖S (x-z)‖ < 1} ⊆ U ∧
      ∀ x ∈ U, ‖S (x-z)‖ < d := by
  let S := T.symm.toContinuousLinearEquiv
  let F := (Homeomorph.subRight z).trans S.toHomeomorph
  have hc : interior (closure U) = U := by
    have hn : (interior U).Nonempty := by rw [hU.1.interior_eq]; exact hU.2.1
    rw [hU.2.2.2.interior_closure_eq_interior_of_nonempty_interior hn,hU.1.interior_eq]
  refine ⟨S,?_,?_⟩
  · have hsub : F ⁻¹' Metric.ball 0 1 ⊆ closure U := by
      intro x hx
      have hx' : T.symm (x-z) ∈ Metric.ball 0 1 := hx
      exact hT.1 ⟨_,Metric.ball_subset_closedBall hx',by simp⟩
    have h := interior_maximal hsub (Metric.isOpen_ball.preimage F.continuous)
    rw [hc] at h
    exact fun x hx => h (by rw [mem_preimage,Metric.mem_ball,dist_zero_right]; exact hx)
  · have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hsub : F '' U ⊆ Metric.closedBall 0 (d:ℝ) := by
      rintro _ ⟨y,hy,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ho U hU z T hT y hy
    have h := interior_maximal hsub (F.isOpenMap _ hU.1)
    rw [interior_closedBall 0 hp.ne'] at h
    intro x hx
    have h' := h (Set.mem_image_of_mem F hx)
    rw [Metric.mem_ball,dist_zero_right] at h'
    exact h'

theorem inverse_norm_le_inradius (hd : 1 ≤ d) (hU : Body U) (z : E d)
    (S : E d →L[ℝ] E d) (hs : 0 < ‖S‖) (hi : {x | ‖S (x-z)‖ < 1} ⊆ U) :
    ‖S‖⁻¹ ≤ inradius U := by
  let : NeZero d := ⟨by omega⟩
  refine le_csSup ?_ ⟨by positivity,z,?_⟩
  · refine ⟨Metric.diam U,?_⟩
    rintro r ⟨hr,y,hy⟩
    have ht := Metric.diam_mono hy hU.2.2.1
    rw [Metric.diam_ball_eq y hr] at ht
    linarith
  · intro x hx
    rw [Metric.mem_ball,dist_eq_norm,← one_div] at hx
    exact hi ((S.le_opNorm _).trans_lt ((lt_div_iff₀' hs).mp hx))

theorem norm_attained (hd : 1 ≤ d) (S : E d →L[ℝ] E d) :
    ∃ v : E d, ‖v‖ = 1 ∧ ‖S v‖ = ‖S‖ := by
  have hn : (Metric.sphere (0 : E d) 1).Nonempty :=
    ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin d) 1,by simp⟩
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn hn S.continuous.norm.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hv
  refine ⟨v,hv,le_antisymm (by simpa [hv] using S.le_opNorm v) ?_⟩
  exact opNorm_le_of_unit_norm (norm_nonneg _) (fun w hw => hm (by simpa using hw))

/-- The short direction is selected by maximizing the norm of the adjoint on the unit sphere. -/
theorem width_from_maps (hd : 1 ≤ d) (hU : Body U) (z : E d) (T : E d ≃L[ℝ] E d)
    (hi : {x | ‖T (x-z)‖ < 1} ⊆ U) (ho : ∀ x ∈ U, ‖T (x-z)‖ < d) :
    ∃ e : E d, ‖e‖ = 1 ∧ ∀ x ∈ U, ∀ y ∈ U, ⟪x-y,e⟫_ℝ < 2*d*inradius U := by
  let S := T.toContinuousLinearMap
  have hp : 0 < ‖S‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    let v : E d := EuclideanSpace.single ⟨0,by omega⟩ 1
    have he : T v = 0 := by change S v = 0; rw [hzero]; rfl
    have hv := T.injective (he.trans T.map_zero.symm)
    have hn : ‖v‖ = 1 := by simp [v]
    simp [hv] at hn
  have hr := inverse_norm_le_inradius hd hU z S hp hi
  obtain ⟨v,hv,hn⟩ := norm_attained hd (ContinuousLinearMap.adjoint S)
  rw [ContinuousLinearMap.adjoint.norm_map] at hn
  refine ⟨‖S‖⁻¹ • ContinuousLinearMap.adjoint S v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hn,inv_mul_cancel₀ hp.ne']
  intro x hx y hy
  have hx' : ‖S (x-z)‖ < d := ho x hx
  have hy' : ‖S (y-z)‖ < d := ho y hy
  have hu : ‖S (x-y)‖ < 2*d := by
    rw [show x-y = (x-z)-(y-z) by abel,map_sub]
    linarith [norm_sub_le (S (x-z)) (S (y-z))]
  have hh : ⟪S (x-y),v⟫_ℝ < 2*d := by
    have h := abs_real_inner_le_norm (S (x-y)) v
    rw [hv,mul_one] at h
    exact ((le_abs_self _).trans h).trans_lt hu
  rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,mul_comm]
  exact (mul_lt_mul_of_pos_right hh (inv_pos.mpr hp)).trans_le
    (mul_le_mul_of_nonneg_left hr (by positivity))

theorem width_bound (hd : 1 ≤ d) (hj : JohnInclusions d) : WidthBound d := by
  intro U hU
  obtain ⟨z,T,hi,ho⟩ := hj U hU
  exact width_from_maps hd hU z T hi ho

end DrumProof
