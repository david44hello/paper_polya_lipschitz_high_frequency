-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreCut
public import DrumProof.WallSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} {u : E m → ℝ} {F : ℝ → ℝ}

theorem compose_test (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0) (hu : u ∈ testFunctions D) :
    F ∘ u ∈ testFunctions D := by
  refine ⟨hF.comp hu.1,hu.2.1.comp_left h₀,?_⟩
  apply Subset.trans _ hu.2.2
  apply closure_mono
  intro x hx
  by_contra h
  have he : u x = 0 := not_not.mp h
  exact hx (by simp [he,h₀])

theorem compose_energy (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0)
    (hd : ∀ x, |deriv F x| ≤ 1) (hu : u ∈ testFunctions D) :
    energy (F ∘ u) ≤ energy u := by
  refine integral_mono (cut_grad_integrable (compose_test hF h₀ hu))
    (cut_grad_integrable hu) fun x => Finset.sum_le_sum fun i _ => ?_
  have hf := (hF.differentiable (by simp) (u x)).hasDerivAt
  have hg := (hu.1.differentiable (by simp) x).hasFDerivAt
  have hp : pd i (F ∘ u) x = deriv F (u x) * pd i u x := by
    unfold pd
    rw [(hf.comp_hasFDerivAt x hg).fderiv]
    rfl
  rw [hp,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hd (u x)) 2)

theorem compose_penalty [IsFiniteMeasure σ] (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0)
    (hc : ∀ x, |F x| ≤ |x|) (hu : u ∈ testFunctions D) :
    (∫ y, (F ∘ u) y ^ 2 ∂σ) ≤ ∫ y, u y ^ 2 ∂σ := by
  refine integral_mono (test_square_int (compose_test hF h₀ hu) σ)
    (test_square_int hu σ) fun x => ?_
  exact sq_le_sq.mpr (hc (u x))

theorem shrink_core [IsFiniteMeasure σ] (hf : volume D ≠ ⊤)
    (hF : ContDiff ℝ ∞ F) (h₀ : F 0 = 0)
    (hd : ∀ x, |deriv F x| ≤ 1) (hc : ∀ x, |F x| ≤ |x|)
    (x : core hD) :
    ∃ y : core hD, (∀ᵐ t, y.val.val t = F (x.val.val t)) ∧
      wallNorm σ y - ‖y.val‖^2 ≤ wallNorm σ x - ‖x.val‖^2 := by
  let u := (smoothCore hD hf x).val
  have hu : u ∈ testFunctions D := (smoothCore hD hf x).property
  have hx : u =ᵐ[volume] x.val.val := smoothCore_rep hD hf x
  have hv := compose_test hF h₀ hu
  obtain ⟨v,hv',he⟩ := section_test hD hv
  let y : core hD := ⟨v,hv'⟩
  have hy : F ∘ u =ᵐ[volume] y.val.val := he
  refine ⟨y,hy.symm.trans (hx.fun_comp F),?_⟩
  have h₁ : mass u = ‖x.val‖^2 := smoothCore_mass hD hf x
  have h₂ : mass (F ∘ u) = ‖y.val‖^2 := (output_sq (u := y.val.val) hy.symm).symm
  rw [wallNorm_eq σ y hv hy,wallNorm_eq σ x hu hx,h₁,h₂]
  linarith only [compose_energy hF h₀ hd hu,compose_penalty (σ := σ) hF h₀ hc hu]

end DrumProof.Grid.Frequency
