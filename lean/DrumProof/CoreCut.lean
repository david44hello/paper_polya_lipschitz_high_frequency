-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SmoothCore
public import DrumProof.CutProduct
public import DrumProof.WindowMask
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D G : Set (E m)} {θ u : E m → ℝ}

def coreCut (hD : MeasurableSet D) (hf : volume D ≠ ⊤) (ht : θ ∈ testFunctions G) :
    core hD →ₗ[ℝ] core hD := by
  let P := smoothCore hD hf
  let M : testFunctions D →ₗ[ℝ] testFunctions D :=
    { toFun := fun v => ⟨θ * v.val,cut_product ht v.property⟩
      map_add' := by
        intro v y
        apply Subtype.ext
        exact mul_add θ v.val y.val
      map_smul' := by
        intro a v
        apply Subtype.ext
        exact mul_smul_comm a θ v.val }
  exact P.symm.toLinearMap.comp (M.comp P.toLinearMap)

theorem coreCut_val (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    (ht : θ ∈ testFunctions G) (x : core hD) :
    (smoothCore hD hf (coreCut hD hf ht x)).val = θ * (smoothCore hD hf x).val := by
  simp [coreCut]

theorem test_square_int (hu : u ∈ testFunctions D) (μ : Measure (E m))
    [IsLocallyFiniteMeasure μ] : Integrable (fun x => u x^2) μ :=
  (show MemLp u 2 μ from hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).integrable_sq

theorem cut_mass_pair (μ : Measure (E m)) [IsLocallyFiniteMeasure μ]
    (ht : θ ∈ testFunctions G) (hu : u ∈ testFunctions D) :
    2*(∫ x, (θ*u) x ^ 2 ∂μ) + (∫ x, u x ^ 2 ∂μ) +
      (∫ x, (θ*(θ*u)) x ^ 2 ∂μ) = ∫ x, (u+θ*(θ*u)) x ^ 2 ∂μ := by
  have hv := cut_product ht hu
  have hw := cut_product ht hv
  have hi : Integrable (fun x => 2 * (θ*u) x ^ 2 + u x ^ 2) μ :=
    ((test_square_int hv μ).const_mul 2).add (test_square_int hu μ)
  rw [← integral_const_mul,← integral_add ((test_square_int hv μ).const_mul 2)
    (test_square_int hu μ),← integral_add hi (test_square_int hw μ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [Pi.mul_apply,Pi.add_apply]; ring

theorem cut_mass_bound (μ : Measure (E m)) [IsLocallyFiniteMeasure μ]
    (ha : ∀ x, |θ x| ≤ 1) (hu : u ∈ testFunctions D) :
    (∫ x, (θ*u) x ^ 2 ∂μ) ≤ ∫ x, u x ^ 2 ∂μ := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (test_square_int hu μ) (Eventually.of_forall fun x => ?_)
  change (θ x * u x)^2 ≤ u x^2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha x) 2)

theorem smooth_mask_sq {hD : MeasurableSet D} (hf : volume D ≠ ⊤)
    (hG : MeasurableSet G) (x : core hD) :
    (∫ y in G, ((smoothCore hD hf x).val y)^2) = ‖mask hG x.val.val‖^2 := by
  rw [mask_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (smoothCore_rep hD hf x)] with y hy
  rw [hy,Real.norm_eq_abs,sq_abs]

theorem cut_local_mass (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hu : u ∈ testFunctions D) :
    mass (θ*u) ≤ ∫ x in G, u x ^ 2 := by
  have h : mass (θ*u) = ∫ x in G, (θ*u) x ^ 2 := by
    rw [← integral_indicator hG]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
    have hz : θ x = 0 := by by_contra hn; exact hx (ht.2.2 (subset_tsupport _ hn))
    simp [hx,hz]
  exact h.trans_le (cut_mass_bound _ ha hu)

end DrumProof.Grid.Frequency
