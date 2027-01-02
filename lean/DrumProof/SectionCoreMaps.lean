-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FreeBasis
public import DrumProof.CoarseEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D S K : Set (E m)}
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hK : MeasurableSet K)

/-- Physical restriction to K, with values extended by zero off K. -/
def sectionRestrict : sectionSpace hD →ₗ[ℝ] sectionSpace hK :=
  ((mask hK).toLinearMap.comp (sectionSpace hD).subtype).codRestrict (sectionSpace hK) (by
    intro u
    apply (section_iff hK _).mpr
    change ∀ᵐ x, x ∉ K → mask hK u.val x = 0
    filter_upwards [mask_ae hK u.val] with x hx
    intro hn
    rw [hx,indicator_of_notMem hn])

private theorem mask_core_inner (u : RealSpace m) (v : sectionSpace hK) :
    ⟪mask hK u,v.val⟫_ℝ = ⟪u,v.val⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hK u,section_support hK v] with x hx hv
  by_cases h : x ∈ K
  · rw [hx,indicator_of_mem h]
  simp [hv h]

theorem sectionRestrict_norm_le (u : sectionSpace hD) :
    ‖sectionRestrict hD hK u‖ ≤ ‖u‖ := by
  change ‖mask hK u.val‖ ≤ ‖u.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae hK u.val] with x hx
  rw [hx]
  by_cases h : x ∈ K
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,norm_zero]
  exact norm_nonneg _

/-- Restricting the adjoint to a smaller section gives its own adjoint. -/
theorem sectionRestrict_Q (hKD : K ⊆ D) (x : FourierSpace m) :
    sectionRestrict hD hK ((sectionMetric hD).Q x) = (sectionMetric hK).Q x := by
  apply ext_inner_right ℝ
  intro v
  have hv : v.val ∈ sectionSpace hD := by
    rw [section_iff]
    exact (section_support hK v).mono fun _ h hn => h (fun hx => hn (hKD hx))
  let w : sectionSpace hD := ⟨v.val,hv⟩
  rw [(sectionMetric hK).adj]
  exact (mask_core_inner hK ((sectionMetric hD).Q x).val v).trans
    ((sectionMetric hD).adj x w)

variable (hKD : K ⊆ D) (hKS : K ⊆ S)

/-- The two physical restrictions agree on adjoint images of every ambient vector. -/
def coreMaps : Barrier.Core (sectionMetric hD) (sectionMetric hS) (sectionSpace hK) where
  left := sectionRestrict hD hK
  right := sectionRestrict hS hK
  contract := sectionRestrict_norm_le hS hK
  common x := (sectionRestrict_Q hD hK hKD x).trans (sectionRestrict_Q hS hK hKS x).symm

theorem coreMaps_left_val (u : sectionSpace hD) :
    ((coreMaps hD hS hK hKD hKS).left u).val = mask hK u.val := rfl

theorem coreMaps_right_val (v : sectionSpace hS) :
    ((coreMaps hD hS hK hKD hKS).right v).val = mask hK v.val := rfl

theorem coreMaps_left_contract (u : sectionSpace hD) :
    ‖(coreMaps hD hS hK hKD hKS).left u‖ ≤ ‖u‖ :=
  sectionRestrict_norm_le hD hK u

theorem coreMaps_right_contract (v : sectionSpace hS) :
    ‖(coreMaps hD hS hK hKD hKS).right v‖ ≤ ‖v‖ :=
  (coreMaps hD hS hK hKD hKS).contract v

/-- The squared norm lost by restriction is exactly the mass on D outside K. -/
theorem coreMaps_norm_sq (u : sectionSpace hD) :
    ‖u‖^2 = ‖(coreMaps hD hS hK hKD hKS).left u‖^2 + ‖mask (hD.diff hK) u.val‖^2 := by
  have he : mask (hD.diff hK) u.val = u.val - mask hK u.val := by
    apply Lp.ext
    filter_upwards [mask_ae (hD.diff hK) u.val,mask_ae hK u.val,
      Lp.coeFn_sub u.val (mask hK u.val),section_support hD u] with x hd hk hs hu
    rw [hd,hs,Pi.sub_apply,hk]
    by_cases hx : x ∈ K
    · simp [hx]
    by_cases hy : x ∈ D
    · simp [hx,hy]
    simp [hx,hy,hu hy]
  have hp : ⟪u.val,mask hK u.val⟫_ℝ = ‖mask hK u.val‖^2 :=
    (mask_core_inner hK u.val (sectionRestrict hD hK u)).symm.trans
      (real_inner_self_eq_norm_sq _)
  change ‖u.val‖^2 = ‖mask hK u.val‖^2 + _
  rw [he,norm_sub_sq_real,hp]
  ring

end DrumProof.Grid.Frequency
