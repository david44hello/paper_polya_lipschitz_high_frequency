-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPassage
public import DrumProof.CoarseSpeed
public import DrumProof.ChannelCountBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Phase Phase.Channel ProjectionLoss
open scoped InnerProductSpace

set_option autoImplicit false

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Transfer across one interval in a finite section with the repaired metric.
The rate uses the same trace and defect correction as the coarse speed bound. -/
theorem coarse_passage (B C : S →ₗ[ℝ] S)
    (hb : B.IsSymmetric) (hb' : ∀ v, 0 ≤ ⟪B v,v⟫_ℝ)
    (hs : C.IsSymmetric) (hu : ∀ v, ⟪C v,v⟫_ℝ ≤ 1/2 * ‖v‖^2)
    (U : Submodule ℝ S) [FiniteDimensional ℝ U] {ρ : ℝ} (hρ : 0 < ρ)
    (J : U →ₗ[ℝ] U) (hJ : ∀ x, J x - compression U C (J x) = x)
    (P : U → ℝ) {n : ℕ}
    {D : U → ℝ} (p : Pencil D
      (fun x : U => ⟪repaired U B ρ x,x⟫_ℝ) (Fin n))
    (hd : ∀ x, D x = ⟪J (repaired U B ρ x),repaired U B ρ x⟫_ℝ - P x)
    {h : ℝ} (hh : 0 < h) (x y : V →ₗ[ℝ] U) :
    Passage (fun z => ⟪repaired U B ρ (x z),x z⟫_ℝ)
      (fun z => ⟪repaired U B ρ (y z),y z⟫_ℝ)
      (fun z => intervalAction (fun v : U => ‖v.val‖^2 - ⟪C v.val,v.val⟫_ℝ) P h (x z) (y z))
      (h * (LinearMap.trace ℝ U (J.comp (repaired U B ρ)) + (Matrix.trace (correction p)).re)) := by
  let M := repaired U B ρ
  have hM : M.IsSymmetric := repaired_symm U hb ρ
  let A : MetricForm U := ⟨(innerₗ U).comp M,
    ⟨fun v w => (hM v w).trans (real_inner_comm _ _)⟩,repaired_positive hb' hρ⟩
  let T := J.comp M
  have hT (z : U) : A.form (T z) z = ⟪J (M z),M z⟫_ℝ := hM (J (M z)) z
  have hp (z : U) (hz : z ≠ 0) : 0 < A.form (T z) z := by
    rw [hT]
    refine inverse_strict U C J hs hu hJ _ ?_
    intro hm
    have hq : 0 < ⟪M z,z⟫_ℝ := A.pos z hz
    simp [hm] at hq
  have hk (z w : U) : 2 * A.form z w ≤
      (‖z.val‖^2 - ⟪C z.val,z.val⟫_ℝ) + A.form (T w) w := by
    rw [hT]
    change 2 * ⟪M z,w⟫_ℝ ≤ _
    rw [hM z w]
    exact kinetic_dual U C J hs hu hJ z (M w)
  rw [correction,Matrix.trace_diagonal,Complex.re_sum]
  intro F c hF
  refine corrected_passage A T p ?_ hp hk hh x y hF
  intro z
  exact (hd z).trans (by rw [hT])

end DrumProof.Barrier
