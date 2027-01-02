-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.IndexKernel
public import DrumProof.ExtendContraction
public import DrumProof.WallShift
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase

variable {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : X → ℝ} {δ : ℝ} {n : ℕ}

private theorem extend_quad (Y : Submodule ℝ X) (j : X →ₗ[ℝ] H)
    (hq : QuadraticOn A) (hp : ∀ x, x ≠ 0 → 0 < A x)
    (hb : ∀ y ∈ Y, ‖j y‖^2 ≤ A y) :
    ∃ Q : X →ₗ[ℝ] H, (∀ y ∈ Y, Q y = j y) ∧ ∀ x, ‖Q x‖^2 ≤ A x := by
  obtain ⟨B,hs,he⟩ := hq
  let b : MetricForm X := ⟨B,hs,fun x hx => (hp x hx).trans_eq (he x)⟩
  let cd := b.core
  let : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ X := InnerProductSpace.ofCore cd.toCore
  have h (x : X) : A x = ‖x‖^2 := (he x).trans (real_inner_self_eq_norm_sq x)
  obtain ⟨Q,hQ,hn⟩ := extend_contraction Y j fun y hy => by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (hb y hy).trans_eq (h y)
  exact ⟨Q,hQ,fun x => (pow_le_pow_left₀ (norm_nonneg _) (hn x) 2).trans_eq (h x).symm⟩

omit [CompleteSpace H] in
private theorem residual_projection (U : Submodule ℝ H) [FiniteDimensional ℝ U]
    (u w : H) (hu : u-w ∈ U) : ‖u‖^2 ≤ ‖w‖^2 + ‖U.starProjection u‖^2 := by
  have he : U.starProjection (u-w) = u-w := U.starProjection_eq_self_iff.mpr hu
  have hs : u - U.starProjection u = w - U.starProjection w := by
    rw [map_sub] at he
    calc
      _ = w - U.starProjection w + ((u-w)-(U.starProjection u-U.starProjection w)) := by abel
      _ = _ := by rw [he,sub_self,add_zero]
  have hx := congrArg (fun v => ‖v‖^2) hs
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_comm (U.starProjection u) u,
    real_inner_comm (U.starProjection w) w] at hx
  have hp (x : H) : ⟪U.starProjection x,x⟫_ℝ = ‖U.starProjection x‖^2 := wall_projection_value U x
  linarith only [hx,hp u,hp w,sq_nonneg ‖U.starProjection w‖]

/-- A form on an arbitrary, possibly incomplete domain, strictly
below the ambient squared norm times δ and with finite positive
index, is dominated by δ times a projection of that rank. -/
theorem index_projection (j : X →ₗ[ℝ] H) (hq : QuadraticOn A) (hd : 0 < δ)
    (hb : ∀ x, x ≠ 0 → A x < δ * ‖j x‖^2)
    (hi : ∀ U : Submodule ℝ X, FiniteDimensional ℝ U →
      (∀ x ∈ U, x ≠ 0 → 0 < A x) → finrank ℝ U ≤ n) :
    ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U), finrank ℝ U ≤ n ∧
      ∀ x, A x ≤ δ * ‖U.starProjection (j x)‖^2 := by
  obtain ⟨L,hL⟩ := kernel_of_index hq hi
  let B (x : X) := ‖j x‖^2 - δ⁻¹ * A x
  have hB : QuadraticOn B := (QuadraticOn.sq_norm j).sub (hq.mul _)
  have hp (x : X) (hx : x ≠ 0) : 0 < B x :=
    sub_pos.mpr ((inv_mul_lt_iff₀ hd).mpr (hb x hx))
  have hw (y : X) (hy : y ∈ LinearMap.ker L) : ‖j y‖^2 ≤ B y := by
    unfold B
    linarith only [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) (hL y hy)]
  obtain ⟨Q,hQ,hn⟩ := extend_quad _ j hB hp hw
  let U := LinearMap.range (j-Q)
  have hk : LinearMap.ker L ≤ LinearMap.ker (j-Q) := by
    intro y hy
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hQ y hy).symm)
  let g := (LinearMap.ker L).liftQ (j-Q) hk
  have he : LinearMap.range g = U := Submodule.range_liftQ _ _ _
  let _ : FiniteDimensional ℝ (X ⧸ LinearMap.ker L) :=
    L.quotKerEquivRange.symm.finiteDimensional
  have hf : FiniteDimensional ℝ U := by rw [← he]; infer_instance
  refine ⟨U,hf,?_,?_⟩
  · rw [← he]
    refine g.finrank_range_le.trans ?_
    rw [L.quotKerEquivRange.finrank_eq]
    simpa [finrank_pi] using Submodule.finrank_le (LinearMap.range L)
  intro x
  have h := residual_projection U (j x) (Q x) (LinearMap.mem_range_self (j-Q) x)
  apply (inv_mul_le_iff₀ hd).mp
  have ht := hn x
  unfold B at ht
  linarith only [h,ht]

end DrumProof.Barrier
