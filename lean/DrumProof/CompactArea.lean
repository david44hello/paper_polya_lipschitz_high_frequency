-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabUse
public import DrumProof.ScaleBody
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric

set_option autoImplicit false

/-- For bounded diameter-to-inradius ratio, the enclosing ball controls
the surface area uniformly at the scale of its radius. -/
theorem compact_area {d : ℕ} (hd : 2 ≤ d) (hi : InballArea d) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ U : Set (E d), Body U → Metric.diam U / inradius U ≤ R →
      surface U ≤ B * (4*(R+1)*inradius U)^(d-1) := by
  have hd' : 1 ≤ d := by omega
  let : NeZero d := ⟨by omega⟩
  refine ⟨d * vol (ball (0 : E d) 1) * (4*(R+1)),
    mul_pos (mul_pos (Nat.cast_pos.mpr hd') (unitBall_drum d).vol_pos) (by positivity),?_⟩
  intro U hU hshape
  have hp := hU.inradius_pos hd'
  let r := 4*(R+1)*inradius U
  have hr : 0 < r := by unfold r; positivity
  have hdiam : diam U < r := ((div_le_iff₀ hp).mp hshape).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hR] : R < 4*(R+1)) hp)
  obtain ⟨x,hx⟩ := hU.2.1
  have hs : U ⊆ ball x r := fun _ hy =>
    mem_ball.mpr ((dist_le_diam_of_mem hU.2.2.1 hy hx).trans_lt hdiam)
  have hv : vol U ≤ vol (ball (0 : E d) 1) * r^d := calc
    vol U ≤ vol (ball x r) := measureReal_mono hs measure_ball_lt_top.ne
    _ = vol (ball (0 : E d) r) := by
      rw [vol,vol,EuclideanSpace.volume_ball,EuclideanSpace.volume_ball]
    _ = _ := Slice.ball_volume hd' hr.le
  apply (mul_le_mul_iff_right₀ hp).mp
  refine (hi U hU).trans ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d)).trans_eq ?_)
  have hpow : r^d = r^(d-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hd']
  rw [hpow]
  unfold r
  ring

end DrumProof.LongSlab
