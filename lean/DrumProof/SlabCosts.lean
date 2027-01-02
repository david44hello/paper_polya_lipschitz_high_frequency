-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab

/-- Choose the section tolerance before the end layer and projection costs
are known. A common lower bound on the radius and aspect ratio then suffices. -/
theorem choose_slab_errors {b ε C : ℝ} (hb : 0 < b) (he : 0 < ε) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T M P : ℝ, 0 < T → 0 ≤ M → 0 ≤ P →
      ∃ J : ℝ, 0 < J ∧ ∀ D R Z Q S : ℝ, 0 < R → J ≤ R → J ≤ D/R →
        0 ≤ Z → 0 ≤ Q → 0 ≤ S → D*Z ≤ C*(R*S) → Q ≤ Z/R →
        2*b*Z + D*(δ*Q) + 2*(T/(R/2)*D)*(M*Q) + P*Z ≤ ε*S := by
  let δ := ε/(3*C)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro T M P hT hM hP
  let J := max (2*b+P) (4*T*M) / δ
  have hJ : 0 < J := by unfold J; positivity
  have hmax : max (2*b+P) (4*T*M) ≤ δ*J := (div_le_iff₀' hδ).mp le_rfl
  refine ⟨J,hJ,?_⟩
  intro D R Z Q S hR hJR hJD hZ hQ hS hDZ hQR
  have hD := (mul_pos hJ hR).trans_le ((le_div_iff₀ hR).mp hJD)
  have hcost : D*Z/R ≤ C*S := by
    rw [div_le_iff₀' hR,mul_left_comm R C S]
    exact hDZ
  have hJZ : J*Z ≤ C*S := calc
    _ ≤ D/R*Z := mul_le_mul_of_nonneg_right hJD hZ
    _ = D*Z/R := div_mul_eq_mul_div _ _ _
    _ ≤ _ := hcost
  have hDQ : D*Q ≤ C*S := calc
    _ ≤ D*(Z/R) := mul_le_mul_of_nonneg_left hQR hD.le
    _ = D*Z/R := (mul_div_assoc _ _ _).symm
    _ ≤ _ := hcost
  have hproj : (2*b+P)*Z ≤ δ*(C*S) := calc
    _ ≤ δ*J*Z := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmax) hZ
    _ = δ*(J*Z) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hJZ hδ.le
  have hend : 4*T*M/R ≤ δ := (div_le_iff₀ hR).mpr
    (((le_max_right _ _).trans hmax).trans (mul_le_mul_of_nonneg_left hJR hδ.le))
  calc
    _ = (2*b+P)*Z + δ*(D*Q) + 4*T*M/R*(D*Q) := by rw [div_div_eq_mul_div]; ring
    _ ≤ δ*(C*S) + δ*(C*S) + δ*(C*S) := add_le_add
      (add_le_add hproj (mul_le_mul_of_nonneg_left hDQ hδ.le))
      (mul_le_mul hend hDQ (mul_nonneg hD.le hQ) hδ.le)
    _ = δ*(3*C)*S := by ring
    _ = ε*S := by rw [show δ*(3*C) = ε from div_mul_cancel₀ _ (by positivity)]

end DrumProof.LongSlab
