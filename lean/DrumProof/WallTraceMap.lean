-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSpectrum
public import DrumProof.CoreExtension
public import DrumProof.SmoothCore
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module Barrier Phase Filter
open scoped ENNReal InnerProductSpace Topology FourierTransform

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    (w : WallSpectrum hD σ)

/-- Trace on the form completion. There is no choice of a volume
representative on the support of the singular measure. -/
structure WallTrace where
  map : w.space →L[ℝ] Lp ℝ 2 σ
  square : ∀ (x : core hD) {u : E m → ℝ}, u ∈ testFunctions D →
    u =ᵐ[volume] x.val.val → ‖map (w.i x)‖^2 = ∫ y, u y ^ 2 ∂σ

theorem wall_trace [IsFiniteMeasure σ] (hf : volume D ≠ ⊤) :
    Nonempty (WallTrace w) := by
  let P := portionMap hD hf MeasurableSet.univ
  have hm (x : core hD) : MemLp (P x) 2 σ :=
    wall_portion_mem x.property MeasurableSet.univ σ
  have hb (x : core hD) : (∫ y, (P x y)^2 ∂σ) ≤ wallNorm σ x := by
    obtain ⟨hu,he⟩ := full_portion_mem hD hf x
    rw [wallNorm_eq σ x hu he]
    exact le_add_of_nonneg_left (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨M,hM⟩ := w.extend_trace σ P hm hb
  refine ⟨⟨M,?_⟩⟩
  intro x u hu he
  rw [hM,
    show P x = u from full_portion_eq hD hf x hu he]

theorem smooth_approximation (z : w.space) :
    ∃ x : ℕ → core hD, Tendsto (fun i => w.i (x i)) atTop (𝓝 z) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (w.dense z)
  choose x hx using hu
  exact ⟨x,by simpa only [hx] using ht⟩

theorem smooth_fourier_energy (T : WallTrace w) (x : core hD) :
    Integrable (fun ξ => kin ξ * ‖𝓕 (toC x.val.val) ξ‖^2) ∧
    (∫ ξ, kin ξ * ‖𝓕 (toC x.val.val) ξ‖^2) =
      ‖w.i x‖^2 - ‖w.J (w.i x)‖^2 - ‖T.map (w.i x)‖^2 := by
  obtain ⟨u,hu,he⟩ := x.property
  have hm : DrumProof.mass u = ‖x.val‖^2 := (output_sq (u := x.val.val) he.symm).symm
  have hc : toC u =ᵐ[volume] toC x.val.val := he.fun_comp Complex.ofReal
  have hF : 𝓕 (toC u) = 𝓕 (toC x.val.val) := by
    funext ξ
    exact Real.fourier_congr_ae hc ξ
  rw [← hF]
  obtain ⟨hi,hi'⟩ := energy_eq_fourier hu
  refine ⟨hi,?_⟩
  rw [← hi',w.agree,← w.norm,wallNorm_eq σ x hu he,hm,T.square x hu he]
  change energy u = ‖x.val‖^2 + energy u + _ - ‖x.val‖^2 - _
  ring

end DrumProof.Grid.Frequency
