-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketTrace
public import DrumProof.ProjectionLoss
public import DrumProof.InverseCost
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module Grid
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (B K : Y →ₗ[ℝ] Y) (U : Submodule ℝ Y) [FiniteDimensional ℝ U]
    {ι κ : Type} [Fintype ι]

/-- Combining twice the off-diagonal contribution with the compression. -/
def crossMap : U →ₗ[ℝ] Y :=
  B.comp ((2 • (LinearMap.id : Y →ₗ[ℝ] Y) - U.starProjection.toLinearMap).comp
    (K.comp U.subtype))

theorem crossMap_pair (x : U) (y : Y) (hb : B.IsSymmetric) :
    ⟪crossMap B K U x,y⟫_ℝ =
      2 * ⟪K x,B y⟫_ℝ - ⟪K x,U.starProjection (B y)⟫_ℝ := by
  change ⟪B ((2:ℕ) • K x - U.starProjection (K x)),y⟫_ℝ = _
  rw [hb,inner_sub_left,two_smul,inner_add_left,U.inner_starProjection_left_eq_right]
  ring

/-- On an eigenvector of the nonnegative metric the omitted term is nonnegative.
No invariance of U under either operator is needed. -/
theorem crossMap_le (hb : B.IsSymmetric) (hk : K.IsSymmetric)
    (hp : ∀ x : Y, 0 ≤ ⟪K x,x⟫_ℝ) (y : Y) {m : ℝ} (hm : 0 ≤ m) (he : B y = m • y) :
    ⟪crossMap B K U (U.orthogonalProjectionOnto y),y⟫_ℝ ≤ ⟪K (B y),y⟫_ℝ := by
  have h := hp (y - U.starProjection y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    hk y (U.starProjection y),real_inner_comm (K (U.starProjection y)) y] at h
  rw [crossMap_pair B K U _ _ hb]
  change 2 * ⟪K (U.starProjection y),B y⟫_ℝ -
    ⟪K (U.starProjection y),U.starProjection (B y)⟫_ℝ ≤ _
  simp only [he,map_smul,real_inner_smul_right,real_inner_smul_left]
  linarith only [mul_nonneg hm h]

theorem cross_sum (hb : B.IsSymmetric) (hk : K.IsSymmetric)
    (hp : ∀ x : Y, 0 ≤ ⟪K x,x⟫_ℝ)
    (b : HilbertBasis κ ℝ Y) (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ B (b i) = m • b i)
    {t : ℝ} (ht : HasSum (fun i => ⟪K (B (b i)),b i⟫_ℝ) t)
    (e : OrthonormalBasis ι ℝ U) :
    ∑ j, ⟪crossMap B K U (e j),(e j : Y)⟫_ℝ ≤ t := by
  have hs := packet_cycle b e U.subtype (crossMap B K U) U.orthogonalProjectionOnto.toLinearMap
    (fun x y => (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x y).symm)
  refine hasSum_le ?_ hs ht
  intro i
  obtain ⟨m,hm,h⟩ := he i
  exact crossMap_le B K U hb hk hp (b i) hm h

/-- Error for the finite metric with a scalar correction. The same norm bound
on the omitted component that corrects the square suffices for the trace. -/
theorem compressed_trace (hb : B.IsSymmetric) (hk : K.IsSymmetric)
    (hp : ∀ x : Y, 0 ≤ ⟪K x,x⟫_ℝ) (hn : ∀ x : Y, ‖K x‖ ≤ 2*‖x‖)
    (b : HilbertBasis κ ℝ Y) (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ B (b i) = m • b i)
    {t : ℝ} (ht : HasSum (fun i => ⟪K (B (b i)),b i⟫_ℝ) t)
    (e : OrthonormalBasis ι ℝ U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ U, ‖B x - U.starProjection (B x)‖ ≤ ρ * ‖x‖) :
    (∑ j, ⟪K (ProjectionLoss.repaired U B ρ (e j) : Y),(e j : Y)⟫_ℝ) ≤
      t + 6*ρ*finrank ℝ U := by
  have h (j : ι) : ⟪K (ProjectionLoss.repaired U B ρ (e j) : Y),(e j : Y)⟫_ℝ ≤
      ⟪crossMap B K U (e j),(e j : Y)⟫_ℝ + 6*ρ := by
    let v := (e j : Y)
    have hv : ‖v‖ = 1 := e.orthonormal.1 j
    have he₁ : ‖K v‖ ≤ 2 := by simpa [hv] using hn v
    have he₂ : ‖B v - U.starProjection (B v)‖ ≤ ρ := by
      simpa only [hv,mul_one] using hloss v (e j).property
    have hg : |⟪K v,B v - U.starProjection (B v)⟫_ℝ| ≤ 2*ρ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul he₁ he₂ (norm_nonneg _) zero_le_two)
    have hg' := (real_inner_le_norm (K v) v).trans
      (mul_le_mul he₁ hv.le (norm_nonneg _) zero_le_two)
    rw [inner_sub_right] at hg
    rw [crossMap_pair B K U _ _ hb,ProjectionLoss.coe_repaired_apply,hk,real_inner_comm,
      inner_add_right,real_inner_smul_right]
    change ⟪K v,U.starProjection (B v)⟫_ℝ + ρ * ⟪K v,v⟫_ℝ ≤
      2*⟪K v,B v⟫_ℝ - ⟪K v,U.starProjection (B v)⟫_ℝ + 6*ρ
    linarith only [(abs_le.mp hg).1,mul_le_mul_of_nonneg_left hg' hρ]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  rw [finrank_eq_card_basis e.toBasis]
  linarith only [hsum,cross_sum B K U hb hk hp b he ht e]

end DrumProof.Phase
