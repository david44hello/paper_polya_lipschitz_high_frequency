-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AmbientExtension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.Compression
open Module
open scoped InnerProductSpace

variable {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Compression D H) (W : Submodule ℝ H) [FiniteDimensional ℝ W]
    (C : D →ₗ[ℝ] D) [FiniteDimensional ℝ (LinearMap.range C)]

private theorem sup_dim (U V : Submodule ℝ H) [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] :
    finrank ℝ (U ⊔ V : Submodule ℝ H) ≤ finrank ℝ U + finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

theorem extension_rank (a : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (p.extend W C a - p.free)) ∧
    finrank ℝ (LinearMap.range (p.extend W C a - p.free)) ≤
      2*finrank ℝ W + finrank ℝ (LinearMap.range C) := by
  let U := W.map p.R
  let V := W.map (p.J.comp (p.Q.comp p.R))
  let Z := (LinearMap.range C).map p.J
  have hsub : LinearMap.range (p.extend W C a - p.free) ≤ U ⊔ (V ⊔ Z) := by
    rintro _ ⟨x,rfl⟩
    have h₁ : p.part W x ∈ U :=
      ⟨_,W.starProjection_apply_mem (p.R x),rfl⟩
    have h₂ : p.J (p.localPart W (p.Q x)) ∈ V :=
      ⟨_,W.starProjection_apply_mem (p.R (p.J (p.Q x))),rfl⟩
    have h₃ : p.J (C (p.Q x)) ∈ Z := ⟨_,⟨p.Q x,rfl⟩,rfl⟩
    have h₄ := (V ⊔ Z : Submodule ℝ H).sub_mem (Submodule.mem_sup_left h₂)
      (Submodule.mem_sup_right h₃)
    change p.free x - (1-a) • p.part W x +
      p.J (p.localPart W (p.Q x) - C (p.Q x)) - p.free x ∈ _
    rw [map_sub,show p.free x - (1-a) • p.part W x +
      (p.J (p.localPart W (p.Q x)) - p.J (C (p.Q x))) - p.free x =
      -((1-a) • p.part W x) + (p.J (p.localPart W (p.Q x)) - p.J (C (p.Q x))) by abel]
    exact Submodule.add_mem_sup (U.neg_mem (U.smul_mem _ h₁)) h₄
  refine ⟨Submodule.finiteDimensional_of_le hsub,(Submodule.finrank_mono hsub).trans ?_⟩
  have hu : finrank ℝ U ≤ finrank ℝ W := Submodule.finrank_map_le _ _
  have hv : finrank ℝ V ≤ finrank ℝ W := Submodule.finrank_map_le _ _
  have hz : finrank ℝ Z ≤ finrank ℝ (LinearMap.range C) := Submodule.finrank_map_le _ _
  have h₁ := sup_dim U (V ⊔ Z)
  have h₂ := sup_dim V Z
  omega

theorem local_rank :
    FiniteDimensional ℝ (LinearMap.range (p.localPart W)) ∧
    finrank ℝ (LinearMap.range (p.localPart W)) ≤ finrank ℝ W := by
  have hsub : LinearMap.range (p.localPart W) ≤ W.map (p.Q.comp p.R) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,W.starProjection_apply_mem (p.R (p.J x)),rfl⟩
  exact ⟨Submodule.finiteDimensional_of_le hsub,
    (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)⟩

/-- A single extension shared by every fine opening in a coarse slab. Its change
from the free metric costs at most three times the original rank. -/
theorem positive_extension [CompleteSpace H] (B : D →ₗ[ℝ] D)
    [FiniteDimensional ℝ (LinearMap.range (p.cut p.free - B))]
    (hs : B.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ)
    (hcap : ∀ x, ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2)
    {a : ℝ} (ha : a ≤ 1) :
    ∃ (T : H →ₗ[ℝ] H) (E : D →ₗ[ℝ] D),
      T.IsSymmetric ∧ E.IsSymmetric ∧
      (∀ x, a * ⟪p.free x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ ∧ ⟪T x,x⟫_ℝ ≤ 3*‖x‖^2) ∧
      (∀ x, 0 ≤ ⟪E x,x⟫_ℝ ∧ ⟪E x,x⟫_ℝ ≤ ‖x‖^2) ∧
      p.cut T = B + a • E ∧
      (∀ x, p.Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪p.free x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range E) ∧
      finrank ℝ (LinearMap.range E) ≤ finrank ℝ (LinearMap.range (p.cut p.free - B)) ∧
      FiniteDimensional ℝ (LinearMap.range (T-p.free)) ∧
      finrank ℝ (LinearMap.range (T-p.free)) ≤
        3*finrank ℝ (LinearMap.range (p.cut p.free - B)) := by
  let R := p.cut p.free - B
  have hr : R.IsSymmetric := by
    intro x y
    simp only [R,LinearMap.sub_apply,inner_sub_left,inner_sub_right,hs x y,
      p.cut_symm p.free_symm x y]
  have him (x) : ⟪R x,x⟫_ℝ ≤ ‖(p.R.comp p.J) x‖^2 := by
    change ⟪p.cut p.free x - B x,x⟫_ℝ ≤ _
    rw [inner_sub_left,p.cut_pair,p.free_value]
    exact sub_le_self _ (hp _)
  obtain ⟨L,hf,hd,hcover⟩ := covering_projection (p.R.comp p.J) R hr him
  have hc (x) : ⟪R x,x⟫_ℝ ≤ ⟪p.localPart L x,x⟫_ℝ := by
    rw [localPart,cut_pair,part_pair,real_inner_self_eq_norm_sq]
    exact hcover x
  have hcb (x) : ⟪p.cut p.free x,x⟫_ℝ - ⟪R x,x⟫_ℝ ≤ 2*‖x‖^2 := by
    simp only [R,LinearMap.sub_apply,inner_sub_left,sub_sub_cancel]
    exact hcap x
  obtain ⟨ht,hk⟩ := p.extension_rank L R a
  refine ⟨p.extend L R a,p.localPart L,p.extend_symm L R hr a,
    p.cut_symm (p.part_symm L),p.extend_bound L R ha hc hcb,p.local_bounds L,
    p.cut_extend L B a,?_,(p.local_rank L).1,(p.local_rank L).2.trans hd,ht,hk.trans ?_⟩
  · intro x hx
    rw [p.extend_pair,hx,inner_zero_right,add_zero]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha) (p.part_le L x).1)
  change 2*finrank ℝ L + finrank ℝ (LinearMap.range R) ≤ 3*finrank ℝ (LinearMap.range R)
  omega

end DrumProof.Barrier.Compression
