-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

variable {m : ℕ}

theorem cap_diff {H a : ℝ} {x y v : E m} {S : Set (E m)}
    (ha : 0 < a) (hx : x ∈ cap S H a v) (hy : y ∈ cap S H a v) :
    |⟪x-y,v⟫_ℝ| ≤ 2*H + a*‖x-y‖ := by
  have upper {x y : E m} (hx : x ∈ cap S H a v) (hy : y ∈ cap S H a v) :
      ⟪x-y,v⟫_ℝ ≤ 2*H + a*‖x-y‖ := by
    obtain ⟨z,hz,hzx⟩ := hx.1
    obtain ⟨u,⟨hu,p,hpy,hs⟩,huv⟩ := hy.2
    have bound (s t : E m) (h : dist s t < H) : ⟪s-t,u⟫_ℝ ≤ H := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hu,mul_one,← dist_eq_norm]
      exact h.le
    have hxy : ⟪x-y,u⟫_ℝ ≤ 2*H := by
      rw [show x-y = (x-z)+(z-p)+(p-y) by rw [sub_add_sub_cancel,sub_add_sub_cancel],
        inner_add_left,inner_add_left]
      rw [dist_comm] at hzx
      linarith only [bound x z hzx,hs z hz,bound p y hpy]
    have he : ⟪x-y,v-u⟫_ℝ ≤ a*‖x-y‖ := by
      rw [real_inner_comm]
      rw [dist_comm,dist_eq_norm] at huv
      exact (real_inner_le_norm _ _).trans (mul_le_mul huv.le le_rfl (norm_nonneg _) ha.le)
    rw [inner_sub_right] at he
    linarith only [hxy,he]
  refine abs_le.mpr ⟨neg_le.mp ?_,upper hx hy⟩
  rw [← inner_neg_left,neg_sub,norm_sub_rev x y]
  exact upper hy hx

theorem cap_open (S : Set (E m)) (H a : ℝ) (v : E m) : IsOpen (cap S H a v) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨⟨z,hz,hzx⟩,u,⟨hu,p,hpx,hs⟩,huv⟩
  refine ⟨ball z H ∩ ball p H,?_,isOpen_ball.inter isOpen_ball,
    mem_ball'.mpr hzx,mem_ball'.mpr hpx⟩
  rintro y ⟨hyz,hyp⟩
  exact ⟨⟨z,hz,mem_ball'.mp hyz⟩,u,⟨hu,p,mem_ball'.mp hyp,hs⟩,huv⟩

end Flat

end DrumProof.Grid.Frequency
