-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreCut
public import DrumProof.WallSpectrum
public import DrumProof.CoreExtension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D G : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {θ : E m → ℝ} {L : ℝ}
    (hf : volume D ≠ ⊤) (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hb : ∀ i x, |pd i θ x| ≤ L)

omit [IsFiniteMeasure σ] in
theorem wall_smooth_norm (x : core hD) :
    let u := (smoothCore hD hf x).val
    wallNorm σ x = mass u + energy u + ∫ y, u y ^ 2 ∂σ :=
  wallNorm_eq σ x (smoothCore hD hf x).property (smoothCore_rep hD hf x)

include hG ha hb in
theorem wall_cut_cont (x : core hD) :
    wallNorm σ (coreCut hD hf ht x) ≤ (2 + 2*(m*L^2))*wallNorm σ x := by
  let u := (smoothCore hD hf x).val
  have hu : u ∈ testFunctions D := (smoothCore hD hf x).property
  have h₁ : mass (θ*u) ≤ mass u := cut_mass_bound volume ha hu
  have h₂ := cut_mass_bound σ ha hu
  have h₃ : (∫ y in G, u y^2) ≤ wallNorm σ x := by
    refine le_trans (setIntegral_le_integral (s := G) (test_square_int hu volume)
      (Eventually.of_forall fun _ => sq_nonneg _)) ?_
    change mass u ≤ _
    exact (smoothCore_mass hD hf x).trans_le (wallNorm_lower σ x)
  have h₄ : 0 ≤ mass u := integral_nonneg fun _ => sq_nonneg _
  have h₅ : 0 ≤ ∫ y, u y^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  rw [wall_smooth_norm hf (coreCut hD hf ht x),coreCut_val]
  change mass (θ*u) + energy (θ*u) + _ ≤ _
  have he : wallNorm σ x = mass u + energy u + ∫ y, u y^2 ∂σ := wall_smooth_norm hf x
  linarith only [h₁,h₂,h₄,h₅,he,cut_energy_bound hG ht ha hb hu,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*((m:ℝ)*L^2) by positivity)]

include hG hb in
theorem wall_cut_pair (w : WallSpectrum hD σ) (x : core hD) :
    let M := coreCut hD hf ht
    ‖w.i (M x)‖^2 ≤ ⟪w.i x,w.i (M (M x))⟫_ℝ + m*L^2*‖mask hG x.val.val‖^2 := by
  intro M
  let u := (smoothCore hD hf x).val
  have hu : u ∈ testFunctions D := (smoothCore hD hf x).property
  have hpair : 2 * wallNorm σ (M x) + wallNorm σ x + wallNorm σ (M (M x)) ≤
      wallNorm σ (x+M (M x)) + 2*(m*L^2)*‖mask hG x.val.val‖^2 := by
    simp only [wall_smooth_norm hf,M,map_add,Submodule.coe_add,coreCut_val]
    have hh : (∫ y in G, u y^2) = ‖mask hG x.val.val‖^2 := smooth_mask_sq hf hG x
    have he := cut_energy_pair hG ht hb hu
    rw [hh] at he
    unfold mass
    dsimp only [u] at *
    linarith only [cut_mass_pair σ ht hu,cut_mass_pair volume ht hu,he]
  simp only [w.norm,map_add,norm_add_sq_real] at hpair
  linarith only [hpair]

include hG ha hb in
theorem wall_cut_extension (w : WallSpectrum hD σ) :
    ∃ M : w.space →L[ℝ] w.space, ∀ x, M (w.i x) = w.i (coreCut hD hf ht x) := by
  exact w.extend_on_core (coreCut hD hf ht) (C := 2 + 2*((m:ℝ)*L^2))
    (by positivity) (wall_cut_cont hf hG ht ha hb)

end DrumProof.Grid.Frequency
