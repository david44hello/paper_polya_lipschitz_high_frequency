-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeTarget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Cone

/-- Each kernel keeps half its margin on a ball of directions. A finite
subcover gives a common support bound and a positive uniform margin. -/
theorem Targets.finite {m : ℕ} [NeZero m] (h : Targets m) : ListTargets m := by
  classical
  intro δ hδ
  let S := sphere (0 : E m) 1
  choose b L ρ hL hρ hf using fun v : S => h δ hδ v (mem_sphere_zero_iff_norm.mp v.property)
  let U := fun v : S => ball v.val (ρ v/2/L v)
  have hcover : S ⊆ ⋃ v : S, U v := by
    intro u hu
    let v : S := ⟨u,hu⟩
    exact mem_iUnion.mpr ⟨v,mem_ball_self (div_pos (half_pos (hρ v)) (hL v))⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : E m) 1).elim_finite_subcover U
    (fun _ => isOpen_ball) hcover
  have hne : s.Nonempty := by
    obtain ⟨u,hu⟩ : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨v,hv,_⟩ := mem_iUnion₂.mp (hs hu)
    exact ⟨v,hv⟩
  obtain ⟨a,_,hmax⟩ := s.exists_max_image L hne
  obtain ⟨c,_,hmin⟩ := s.exists_min_image ρ hne
  refine ⟨s.card,fun i => b (s.equivFin.symm i).val,L a,min 1 (ρ c/2),hL a,
    lt_min one_pos (half_pos (hρ c)),min_le_left _ _,?_⟩
  intro u hu
  obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp (hs (mem_sphere_zero_iff_norm.mpr hu))
  refine ⟨s.equivFin ⟨v,hv⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  change dist u v.val < ρ v/2/L v at hd
  rw [dist_eq_norm,lt_div_iff₀ (hL v),mul_comm] at hd
  intro x hx
  obtain ⟨hxL,hxρ⟩ := hf v x hx
  refine ⟨hxL.trans_le (hmax v hv),?_⟩
  have he := (real_inner_le_norm x (u-v.val)).trans_lt
    ((mul_le_mul_of_nonneg_right hxL.le (norm_nonneg _)).trans_lt hd)
  rw [inner_sub_right] at he
  linarith only [he,hxρ,hmin v hv,min_le_right (1:ℝ) (ρ c/2)]

end Cone

end DrumProof.Grid.Frequency
