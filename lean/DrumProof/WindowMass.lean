-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowMask
public import DrumProof.WeakPlane
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {S A B : Set (E m)} {u : E m → ℝ} {C : ℝ}

theorem window_mem (hu : u ∈ testFunctions S) (x : RealSpace m) :
    MemLp (fun t => u t * x t) 2 := by
  obtain ⟨D,hD⟩ := hu.2.1.exists_bound_of_continuous hu.1.continuous
  refine ((Lp.memLp x).const_smul D).mono
    (hu.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) ?_
  filter_upwards with t
  rw [norm_mul,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_right ((hD t).trans (le_abs_self D)) (norm_nonneg _)

/-- Plancherel for a smooth window and a mere square-integrable vector. -/
theorem window_mass (hu : u ∈ testFunctions S) (x : RealSpace m) :
    Integrable (fun ξ => ‖windowFT u x ξ‖^2) ∧
    (∫ ξ, ‖windowFT u x ξ‖^2) = ∫ t, ‖u t * x t‖^2 := by
  have ha := window_mem hu x
  let v := ha.toLp _
  have hi : Integrable (fun t => u t * x t) :=
    (hu.1.continuous.memLp_of_hasCompactSupport (p := 2) hu.2.1).integrable_mul (Lp.memLp x)
  have he : ⇑(fourierEmbedding m v) =ᵐ[volume] windowFT u x :=
    (embedding_ae v (hi.congr ha.coeFn_toLp.symm)).trans
      (Eventually.of_forall fun ξ => Real.fourier_congr_ae (ha.coeFn_toLp.fun_comp Complex.ofReal) ξ)
  have hs : (fun ξ => ‖fourierEmbedding m v ξ‖^2) =ᵐ[volume]
      (fun ξ => ‖windowFT u x ξ‖^2) := he.mono fun _ h => congrArg (fun s : ℂ => ‖s‖^2) h
  refine ⟨(Lp.memLp _).norm.integrable_sq.congr hs,?_⟩
  rw [← integral_congr_ae hs,norm_integral,(fourierEmbedding m).norm_map,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun s : ℝ => ‖s‖^2) ht

theorem window_upper (hu : u ∈ testFunctions S) (hb : ∀ t, |u t| ≤ C)
    (hA : MeasurableSet A) (hz : ∀ t ∉ A, u t = 0) (x : RealSpace m) :
    (∫ ξ, ‖windowFT u x ξ‖^2) ≤ C^2 * ‖mask hA x‖^2 := by
  rw [(window_mass hu x).2,mask_sq,← integral_indicator hA,← integral_const_mul]
  apply integral_mono (window_mem hu x).norm.integrable_sq
    (((Lp.memLp x).norm.integrable_sq.indicator hA).const_mul _)
  intro t
  change ‖u t * x t‖^2 ≤ C^2 * A.indicator (fun s => ‖x s‖^2) t
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht,norm_mul,mul_pow,Real.norm_eq_abs (u t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb t) 2) (sq_nonneg _)
  simp [ht,hz t ht]

theorem window_lower (hu : u ∈ testFunctions S) (hA : MeasurableSet A)
    (ho : ∀ t ∈ A, ∀ᶠ y in 𝓝 t, u y = 1) (x : RealSpace m) :
    ‖mask hA x‖^2 ≤ ∫ ξ, ‖windowFT u x ξ‖^2 := by
  rw [(window_mass hu x).2,mask_sq,← integral_indicator hA]
  apply integral_mono ((Lp.memLp x).norm.integrable_sq.indicator hA) (window_mem hu x).norm.integrable_sq
  intro t
  change A.indicator (fun s => ‖x s‖^2) t ≤ ‖u t * x t‖^2
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht,(ho t ht).self_of_nhds,one_mul]
  rw [indicator_of_notMem ht]
  exact sq_nonneg _

/-- The derivatives of a smooth window vanish off the transition region.
The outer set need not be open. -/
theorem window_flat (hu : u ∈ testFunctions B)
    (ho : ∀ t ∈ A, ∀ᶠ y in 𝓝 t, u y = 1) (t : E m) (ht : t ∉ B \ A) :
    lap u t = 0 ∧ ∀ i, pd i u t = 0 := by
  have hc : ∃ c : ℝ, u =ᶠ[𝓝 t] fun _ => c := by
    by_cases h : t ∈ A
    · exact ⟨1,ho t h⟩
    have hn : t ∉ tsupport u := fun e => ht ⟨hu.2.2 e,h⟩
    exact ⟨0,notMem_tsupport_iff_eventuallyEq.mp hn⟩
  obtain ⟨c,hc⟩ := hc
  have hp (i : Fin m) : pd i u =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hc.fderiv (𝕜 := ℝ)] with y hy
    simp [pd,hy]
  refine ⟨?_,fun i => (hp i).self_of_nhds⟩
  rw [lap,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change fderiv ℝ (pd i u) t (EuclideanSpace.single i 1) = 0
  rw [(hp i).fderiv_eq (𝕜 := ℝ),fderiv_const_apply]
  rfl

end DrumProof.Grid.Frequency
