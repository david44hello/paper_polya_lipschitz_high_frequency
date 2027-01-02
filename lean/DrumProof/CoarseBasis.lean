-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseSpeed
public import DrumProof.FreeBasis
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Phase
open scoped InnerProductSpace

set_option autoImplicit false

variable {H S : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (q : Compression S H) {T : H →ₗ[ℝ] H}

theorem cut_sub_free_symm (h : Cap T) :
    (q.cut T - q.cut q.free).IsSymmetric :=
  (q.cut_symm h.symm).sub (q.cut_symm q.free_symm)

theorem cut_sub_free_norm_le (h : Cap T) (x : S) :
    ‖(q.cut T - q.cut q.free) x‖ ≤ 4 * ‖x‖ := by
  have ht : ‖q.cut T x‖ ≤ 3 * ‖q.J x‖ :=
    (q.restriction (T (q.J x))).trans (h.norm_le _)
  have hf : ‖q.cut q.free x‖ ≤ ‖q.J x‖ :=
    (q.restriction _).trans ((q.contract _).trans (q.contract _))
  rw [LinearMap.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add ht hf).trans ?_)
  rw [q.norm_ext]
  exact le_of_eq (by ring)

/-- A finite-rank perturbation of the free comparison operator retains a full
Hilbert basis of eigenvectors after compression. -/
theorem coarse_basis [CompleteSpace S] (h : Cap T)
    [FiniteDimensional ℝ (LinearMap.range (T - q.free))] (hc : IsCompactOperator q.operator) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ S), ∀ i, ∃ m : ℝ, 0 ≤ m ∧ q.cut T (b i) = m • b i := by
  let D := q.cut T - q.cut q.free
  have hd : FiniteDimensional ℝ (LinearMap.range D) :=
    (cut_rank q (T := T) (B := q.free)).1
  let A := D.rangeRestrict.mkContinuous 4 (cut_sub_free_norm_le q h)
  have hk : IsCompactOperator D :=
    (isCompactOperator_of_locallyCompactSpace_dom A).clm_comp (LinearMap.range D).subtypeL
  have hs : IsCompactOperator (q.cut T - q.cut q.free + q.cut q.free) := hk.add hc
  rw [sub_add_cancel] at hs
  refine compact_basis (T := ContinuousLinearMap.mkOfIsCompactOperator hs) hs
    (q.cut_symm h.symm) ?_
  intro x
  change 0 ≤ ⟪q.cut T x,x⟫_ℝ
  rw [q.cut_pair]
  exact h.positive _

end DrumProof.Barrier
