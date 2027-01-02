-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Frame
public import DrumProof.CylinderTransport
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open scoped InnerProductSpace

set_option autoImplicit false

variable {d : ℕ} {e : E d} {w : E (d-1)}

/-- Use the transverse direction `f.trans w` as the first axis, sending `w` to `e`
in the new transverse frame and keeping the old action on the complement of `w`. -/
def Frame.swap (f : Frame e) (he : ‖e‖ = 1) (hw : ‖w‖ = 1) : Frame (f.trans w) := by
  have hperp (v : E (d-1)) : ⟪e,f.trans v⟫_ℝ = 0 := by
    rw [real_inner_comm,f.orthogonal]
  let T : E (d-1) →ₗᵢ[ℝ] E d := {
    toFun u := ⟪u,w⟫_ℝ • e + f.trans (u - ⟪u,w⟫_ℝ • w)
    map_add' u v := by
      rw [inner_add_left,add_smul,add_smul,add_sub_add_comm,map_add,add_add_add_comm]
    map_smul' c u := by
      rw [real_inner_smul_left,mul_smul,mul_smul,← smul_sub,map_smul,
        RingHom.id_apply,smul_add]
    norm_map' u := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖⟪u,w⟫_ℝ • e + f.trans (u - ⟪u,w⟫_ℝ • w)‖^2 = ‖u‖^2
      rw [norm_add_sq_real,real_inner_smul_left,hperp,mul_zero,mul_zero,add_zero,
        f.trans.norm_map,norm_sub_sq_real,real_inner_smul_right,norm_smul,he,mul_one,
        Real.norm_eq_abs,sq_abs,norm_smul,hw,mul_one,Real.norm_eq_abs,sq_abs]
      ring
  }
  have hT (u : E (d-1)) : T u = ⟪u,w⟫_ℝ • e + f.trans (u - ⟪u,w⟫_ℝ • w) := rfl
  refine ⟨T,?_,?_⟩
  · intro u
    rw [hT,inner_add_left,real_inner_smul_left,hperp,mul_zero,zero_add,
      f.trans.inner_map_map,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hw,one_pow,mul_one,sub_self]
  · intro p hp
    obtain ⟨⟨x,v⟩,rfl⟩ := f.point_surjective he p
    have hv : ⟪v,w⟫_ℝ = 0 := by
      change ⟪x • e + f.trans v,f.trans w⟫_ℝ = 0 at hp
      rwa [inner_add_left,real_inner_smul_left,hperp,mul_zero,zero_add,
        f.trans.inner_map_map] at hp
    refine ⟨x • w + v,?_⟩
    rw [hT,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,
      one_pow,mul_one,hv,add_zero,add_sub_cancel_left]
    rfl

theorem Frame.swap_point (f : Frame e) (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (g : Frame w)
    (x y : ℝ) (z : E (d-1-1)) :
    (f.swap he hw).point (y,g.point (x,z)) = f.point (x,g.point (y,z)) := by
  have hT (u : E (d-1)) :
      (f.swap he hw).trans u = ⟪u,w⟫_ℝ • e + f.trans (u - ⟪u,w⟫_ℝ • w) := rfl
  simp [Frame.point,hT,inner_add_left,real_inner_smul_left,g.orthogonal,hw,add_left_comm]

/-- Swap two successive axial coordinates without changing the remaining coordinates. -/
theorem frame_swap (_hd : 2 ≤ d) (f : Frame e) (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (g : Frame w) :
    ∃ (a : E (d-1)) (h : Frame (f.trans w)) (k : Frame a), ‖a‖ = 1 ∧
      ∀ (x y : ℝ) (z : E (d-1-1)),
        h.point (y,k.point (x,z)) = f.point (x,g.point (y,z)) :=
  ⟨w,f.swap he hw,g,hw,f.swap_point he hw g⟩

end DrumProof.Grid
