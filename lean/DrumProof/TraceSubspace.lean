-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelList
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel

set_option autoImplicit false

variable {X Y V : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] [AddCommGroup V] [Module ℝ V]

omit [FiniteDimensional ℝ X] in
/-- Equal quadratic traces induce an isometry from the range of the second trace. -/
theorem range_trace (A : MetricForm X) (B : MetricForm Y) (x : V →ₗ[ℝ] X) (y : V →ₗ[ℝ] Y)
    (h : ∀ z, A.form (x z) (x z) = B.form (y z) (y z)) :
    ∃ j : LinearMap.range y →ₗ[ℝ] X, (∀ z, j (y.rangeRestrict z) = x z) ∧
      ∀ u v, A.form (j u) (j v) = B.form u.val v.val := by
  obtain ⟨g, hg⟩ := y.rangeRestrict.exists_rightInverse_of_surjective y.range_rangeRestrict
  have hy (u : LinearMap.range y) : y (g u) = u.val :=
    congrArg Subtype.val (show y.rangeRestrict (g u) = u from LinearMap.congr_fun hg u)
  let j := x.comp g
  refine ⟨j, ?_, ?_⟩
  · intro z
    have hz : y (g (y.rangeRestrict z) - z) = 0 := by
      rw [map_sub, hy]
      exact sub_self (y z)
    apply sub_eq_zero.mp
    change x (g (y.rangeRestrict z)) - x z = 0
    rw [← map_sub]
    apply A.definite
    rw [h, hz, map_zero]
  intro u v
  have hd (w : LinearMap.range y) : A.form (j w) (j w) = B.form w.val w.val := by
    rw [← hy w]
    exact h (g w)
  have he := hd (u + v)
  simp only [map_add, LinearMap.add_apply, Submodule.coe_add] at he
  rw [A.symm.eq (j v) (j u), B.symm.eq v.val u.val] at he
  linarith only [he, hd u, hd v]

/-- The metric induced on a linear subspace. -/
def restrict_metric (B : MetricForm Y) (U : Submodule ℝ Y) : MetricForm U where
  form := B.form.comp U.subtype U.subtype
  symm := ⟨fun u v => B.symm.eq u.val v.val⟩
  pos u hu := B.pos u.val (fun h => hu (Subtype.ext h))

/-- Orthogonal projection onto a subspace contracts the quadratic form. -/
theorem metric_projection (B : MetricForm Y) (U : Submodule ℝ Y) :
    ∃ R : Y →ₗ[ℝ] U, (∀ u : U, R u.val = u) ∧
      ∀ v, B.form (R v).val (R v).val ≤ B.form v v := by
  let C := restrict_metric B U
  let R := (C.form.toDual C.nondeg).symm.toLinearMap.comp (B.form.domRestrict₂ U)
  have hp (v : Y) (u : U) : B.form (R v).val u.val = B.form v u.val :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := C.nondeg) (B.form.domRestrict₂ U v) u
  refine ⟨R, fun u => (C.form.toDual C.nondeg).symm_apply_apply u, ?_⟩
  intro v
  have hn : 0 ≤ B.form (v - (R v).val) (v - (R v).val) :=
    B.core.re_inner_nonneg _
  simp only [map_sub, LinearMap.sub_apply] at hn
  rw [B.symm.eq (R v).val v, ← hp v (R v)] at hn
  linarith only [hn]

end DrumProof.Phase.Channel
