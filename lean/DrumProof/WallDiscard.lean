-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionCoreMaps
public import DrumProof.Discard
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory LowBand
open scoped InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D S K : Set (E m)}
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hK : MeasurableSet K)

/-- Include a section on K in the section on D by extension by zero. -/
def sectionExtend (hKD : K ⊆ D) : sectionSpace hK →ₗ[ℝ] sectionSpace hD :=
  Submodule.inclusion (by
    intro u hu
    apply (section_iff hD u).mpr
    exact ((section_iff hK u).mp hu).mono fun _ h hn => h (fun hx => hn (hKD hx)))

theorem sectionExtend_val (hKD : K ⊆ D) (v : sectionSpace hK) :
    (sectionExtend hD hK hKD v).val = v.val := by
  unfold sectionExtend
  rw [Submodule.coe_inclusion]

theorem sectionExtend_norm (hKD : K ⊆ D) (v : sectionSpace hK) :
    ‖sectionExtend hD hK hKD v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe,sectionExtend_val,Submodule.norm_coe]

/-- Restriction is adjoint to extension by zero. -/
theorem sectionRestrict_extend_inner (hKD : K ⊆ D)
    (u : sectionSpace hD) (v : sectionSpace hK) :
    ⟪sectionRestrict hD hK u,v⟫_ℝ = ⟪u,sectionExtend hD hK hKD v⟫_ℝ := by
  rw [Submodule.coe_inner _ _ v,Submodule.coe_inner _ u,sectionExtend_val]
  change ⟪mask hK u.val,v.val⟫_ℝ = ⟪u.val,v.val⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hK u.val,section_support hK v] with x hx hv
  by_cases h : x ∈ K
  · rw [hx,indicator_of_mem h]
  simp [hv h]

/-- Control the mass lost outside the core by imposing conditions on the output
restricted to D outside K. -/
theorem wall_discard_conditions (hKD : K ⊆ D) (hKS : K ⊆ S)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : sectionSpace hD →ₗ[ℝ] sectionSpace hD) (hs : B.IsSymmetric)
    (hp : ∀ w, 0 ≤ ⟪B w,w⟫_ℝ)
    (T : sectionSpace (hD.diff hK) →ₗ[ℝ] F) {C t : ℝ} (ht : 0 < t)
    (htr : TraceBound ⊤ LinearMap.id T C)
    (he : let J := sectionExtend hD (hD.diff hK) sdiff_subset
          ∀ v, ⟪B (J v),J v⟫_ℝ ≤ ‖T v‖^2 + t/16 * ‖v‖^2) :
    ∃ n : ℕ, (n:ℝ) * t ≤ 16*C ∧ ∃ A : sectionSpace hD →ₗ[ℝ] (Fin n → ℝ),
      ∀ w, A w = 0 → ‖B w‖^2 ≤
        ‖(coreMaps hD hS hK hKD hKS).left (B w)‖^2 + t/8 * ⟪B w,w⟫_ℝ := by
  obtain ⟨n,hn,A,hA⟩ := Barrier.discard_conditions B hs hp
    (sectionRestrict hD (hD.diff hK)) (sectionExtend hD (hD.diff hK) sdiff_subset)
    (sectionRestrict_extend_inner hD (hD.diff hK) sdiff_subset) T ht htr he
  refine ⟨n,hn,A,?_⟩
  intro w hw
  rw [coreMaps_norm_sq hD hS hK hKD hKS (B w)]
  exact add_le_add le_rfl (hA w hw)

end DrumProof.Grid.Frequency
