-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

variable {m : ℕ} {S : Set (E m)}

/-- An interior ball keeps nearby supporting normals away from opposite directions. -/
theorem no_opposite {x z v u : E m} {r H η a : ℝ} (hr : 0 < r) (hh : H ≤ r)
    (ha : 0 < a) (he : 0 < η) (hη : 4*η ≤ a) (hH : 4*H ≤ a*r)
    (hs : S ⊆ ball 0 r) (hi : ball z (a*r) ⊆ S) (hz : Zone S H x)
    (hv : Near S x H v) (hu : Near S x H u) : η ≤ dist v (-u) := by
  have har := mul_pos ha hr
  have hxz : ‖x-z‖ ≤ 3*r := by
    obtain ⟨y,hy,hyx⟩ := hz
    have hz₀ := mem_ball.mp (hs (hi (mem_ball_self har)))
    have hy₀ := mem_ball.mp (hs hy)
    rw [← dist_eq_norm,dist_comm x z]
    linarith only [dist_triangle z 0 y,dist_comm 0 y,dist_triangle z y x,hz₀,hy₀,hyx,hh]
  have proj (w : E m) (hw : Near S x H w) : a*r/2 ≤ ⟪x-z,w⟫_ℝ := by
    obtain ⟨hn,p,hp,hsupp⟩ := hw
    have ht : z + (3*a*r/4) • w ∈ ball z (a*r) := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (by positivity),hn,mul_one]
      linarith only [har]
    have ht' := hsupp _ (hi ht)
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hn,one_pow,mul_one] at ht'
    have hpx := real_inner_le_norm (p-x) w
    rw [hn,mul_one,← dist_eq_norm,inner_sub_left] at hpx
    rw [inner_sub_left]
    linarith only [ht',hpx,hp,hH]
  rw [dist_eq_norm,sub_neg_eq_add]
  apply le_of_mul_le_mul_left _ (show 0 < 3*r by positivity)
  calc
    3*r*η ≤ a*r := by linarith only [mul_le_mul_of_nonneg_right hη hr.le,mul_pos he hr]
    _ ≤ ⟪x-z,v+u⟫_ℝ := by
      rw [inner_add_right]
      linarith only [proj v hv,proj u hu]
    _ ≤ ‖x-z‖ * ‖v+u‖ := real_inner_le_norm _ _
    _ ≤ 3*r * ‖v+u‖ := mul_le_mul_of_nonneg_right hxz (norm_nonneg _)

theorem interior_ball {r a : ℝ} (h : vol S - vol (innerLayer S (a*r)) < vol S) :
    ∃ z, ball z (a*r) ⊆ S := by
  have hne : (innerLayer S (a*r)).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro hempty
    simp [hempty,vol] at h
  obtain ⟨z,t,ht,hz⟩ := hne
  exact ⟨z,(ball_subset_ball ht.le).trans hz⟩

end Flat

end DrumProof.Grid.Frequency
