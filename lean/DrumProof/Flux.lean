-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e f : E d}

theorem crossFluxes_subset (U : Set (E d)) (e : E d) : crossFluxes U e ⊆ fluxes U := by
  rintro s ⟨X,hX,hc,hb,rfl⟩
  exact ⟨X,hX,hc,fun x => (hb x).1,rfl⟩

theorem FinitePerimeter.cross (h : FinitePerimeter U) (e : E d) :
    BddAbove (crossFluxes U e) := BddAbove.mono (crossFluxes_subset U e) h

theorem zero_cross (U : Set (E d)) (e : E d) : 0 ∈ crossFluxes U e := by
  refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, by simp, ?_⟩
  simp [divField]

theorem cross_nonneg (h : BddAbove (crossFluxes U e)) : 0 ≤ crossArea U e :=
  le_csSup h (zero_cross U e)

theorem perimeter_nonneg (h : FinitePerimeter U) : 0 ≤ perimeter U :=
  le_csSup h (crossFluxes_subset U 0 (zero_cross U 0))

theorem div_integrable {X : E d → E d} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    Integrable (divField X) := by
  let L := fun T : E d →L[ℝ] E d => ∑ i : Fin d, T (EuclideanSpace.single i 1) i
  have hL : Continuous L := by unfold L; fun_prop
  exact (hL.comp (hX.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := L) (by simp [L]))

theorem div_sub {X Y : E d → E d} (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (x : E d) : divField (X - Y) x = divField X x - divField Y x := by
  have hx := (hX.differentiable (by norm_num)) x
  have hy := (hY.differentiable (by norm_num)) x
  simp [divField, fderiv_sub hx hy, Finset.sum_sub_distrib]

theorem split_norm (he : ‖e‖ = 1) (v : E d) :
    ‖⟪v,e⟫_ℝ • e‖ ≤ ‖v‖ ∧ ‖v - ⟪v,e⟫_ℝ • e‖ ≤ ‖v‖ := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, he, mul_one]; simpa [he] using abs_real_inner_le_norm v e
  · have h := norm_sub_sq_real v (⟪v,e⟫_ℝ • e)
    rw [real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h
    nlinarith [sq_nonneg ⟪v,e⟫_ℝ, norm_nonneg v]

/-- Two orthogonal transverse directions suffice to detect full variation.
Split each test field into its component along e and the remainder. -/
theorem perimeter_le_two_cross (hp : FinitePerimeter U) (he : ‖e‖ = 1) (hef : ⟪e,f⟫_ℝ = 0) :
    perimeter U ≤ crossArea U e + crossArea U f := by
  apply csSup_le ⟨0, crossFluxes_subset U e (zero_cross U e)⟩
  rintro s ⟨X,hX,hc,hb,rfl⟩
  let Y := fun x => ⟪X x,e⟫_ℝ • e
  have hY : ContDiff ℝ 1 Y := (hX.inner ℝ contDiff_const).smul contDiff_const
  have hcy : HasCompactSupport Y := by
    exact hc.comp_left (g := fun v => ⟪v,e⟫_ℝ • e) (by simp)
  have h₁ : (∫ x in U, divField (X-Y) x) ≤ crossArea U e := by
    apply le_csSup (hp.cross e)
    refine ⟨X-Y,hX.sub hY,hc.sub hcy,?_,rfl⟩
    intro x
    refine ⟨(split_norm he (X x)).2.trans (hb x), ?_⟩
    simp [Y, inner_sub_left, real_inner_smul_left, he]
  have h₂ : (∫ x in U, divField Y x) ≤ crossArea U f := by
    apply le_csSup (hp.cross f)
    refine ⟨Y,hY,hcy,?_,rfl⟩
    intro x
    exact ⟨(split_norm he (X x)).1.trans (hb x), by simp [Y, real_inner_smul_left, hef]⟩
  simp_rw [div_sub hX hY] at h₁
  rw [integral_sub (div_integrable hX hc).integrableOn (div_integrable hY hcy).integrableOn] at h₁
  exact (sub_le_iff_le_add.mp h₁).trans (add_le_add_right h₂ _)

theorem orthogonal_axes (hd : 2 ≤ d) :
    ∃ e f : E d, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e,f⟫_ℝ = 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨EuclideanSpace.single i 1, EuclideanSpace.single j 1, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [EuclideanSpace.inner_single_left, hij]

end DrumProof
