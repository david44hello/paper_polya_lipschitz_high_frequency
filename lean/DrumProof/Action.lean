-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Inertia
public import DrumProof.Junction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module
open scoped InnerProductSpace

variable {V X Y : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]

/-- A metric for taking inertia on a finite trial space. -/
def auxiliaryMetric (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    MetricForm V := by
  let e := (finBasis ℝ V).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ V) → ℝ)).symm
  let A : LinearMap.BilinForm ℝ V := LinearMap.compl₂
    ((innerₗ (EuclideanSpace ℝ (Fin (finrank ℝ V)))).comp e.toLinearMap) e.toLinearMap
  refine ⟨A,⟨fun x y => real_inner_comm (e y) (e x)⟩,?_⟩
  intro x hx
  change 0 < ⟪e x,e x⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hx))

/-- Number of strict negative directions in a symmetric form. -/
def negIndex [FiniteDimensional ℝ V] (F : LinearMap.BilinForm ℝ V) :=
  positiveIndex (fun v => -F v v)

theorem nonnegative_kernel [FiniteDimensional ℝ V] (F : LinearMap.BilinForm ℝ V) (hf : F.IsSymm) :
    ∃ g : V →ₗ[ℝ] (Fin (negIndex F) → ℝ), ∀ v, g v = 0 → 0 ≤ F v v := by
  let p := (auxiliaryMetric V).pencil hf
  have h : negIndex F = p.below 0 := by
    simpa [negIndex,diag] using (p.below_index 0)
  rw [h]
  let e := (finBasis ℝ (p.Low 0 → ℝ)).equivFun
  have hdim : finrank ℝ (p.Low 0 → ℝ) = p.below 0 := Module.finrank_pi ℝ
  rw [← hdim]
  refine ⟨e.toLinearMap.comp (p.restrict 0),?_⟩
  intro v hv
  have hv' : p.restrict 0 v = 0 := e.injective (show e (p.restrict 0 v) = e 0 by
    rw [map_zero]; exact hv)
  simpa [diag] using p.high_energy 0 hv'

/-- Removing the stationary path at the terminal value. The form F includes the
left boundary term and G represents the outgoing momentum. -/
theorem remove_stationary (F : LinearMap.BilinForm ℝ X) (hf : F.IsSymm)
    (G : LinearMap.BilinForm ℝ Y) (out : X →ₗ[ℝ] Y) (lift : Y →ₗ[ℝ] X)
    (right : ∀ y, out (lift y) = y) (weak : ∀ y x, F (lift y) x = G y (out x)) :
    ∃ r : X →ₗ[ℝ] (LinearMap.ker out), ∀ x,
      F x x = F (r x) (r x) + G (out x) (out x) := by
  let r := LinearMap.id - lift.comp out
  have hr (x : X) : r x ∈ LinearMap.ker out := by
    rw [LinearMap.mem_ker]
    simp [r,right]
  refine ⟨r.codRestrict (LinearMap.ker out) hr,?_⟩
  intro x
  change F x x = F (x - lift (out x)) (x - lift (out x)) + _
  simp only [map_sub,LinearMap.sub_apply,hf.eq x (lift (out x)),weak,right]
  ring

/-- Count the independent linear conditions on a trial space, allowing zero spaces. -/
theorem count_constraints [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]
    (a : ι → ℕ) (g : ∀ i, V →ₗ[ℝ] (Fin (a i) → ℝ))
    (h : ∀ v, (∀ i, g i v = 0) → v = 0) : finrank ℝ V ≤ ∑ i, a i := by
  have hinj : Function.Injective (LinearMap.pi g) :=
    (injective_iff_map_eq_zero _).mpr (fun v hv => h v (fun i => congrFun hv i))
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hd
  simpa [Module.finrank_pi] using hd

/-- The path and the stationary path may live in an infinite space. Only their residual
trial span is used when bounding the number of conditions for one interval. -/
theorem interval_constraints [FiniteDimensional ℝ V]
    (F : LinearMap.BilinForm ℝ X) (hf : F.IsSymm) (G : LinearMap.BilinForm ℝ Y)
    (out : X →ₗ[ℝ] Y) (lift : Y →ₗ[ℝ] X) (path : V →ₗ[ℝ] X)
    (right : ∀ y, out (lift y) = y) (weak : ∀ y x, F (lift y) x = G y (out x))
    (a : ℕ) (bound : ∀ W : Submodule ℝ X, FiniteDimensional ℝ W → W ≤ LinearMap.ker out →
      (∀ x ∈ W, x ≠ 0 → F x x < 0) → finrank ℝ W ≤ a) :
    ∃ m ≤ a, ∃ g : V →ₗ[ℝ] (Fin m → ℝ),
      ∀ v, g v = 0 → G (out (path v)) (out (path v)) ≤ F (path v) (path v) := by
  obtain ⟨r,hr⟩ := remove_stationary F hf G out lift right weak
  let R := (LinearMap.ker out).subtype.comp (r.comp path)
  let H := F.comp R R
  have hn : negIndex H ≤ a := by
    apply positiveIndex_le
    intro U hu
    have hi : Function.Injective (R.comp U.subtype) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hne
      have hneg : 0 < -F (R v.val) (R v.val) := hu _ v.property (by simpa using hne)
      change R v.val = 0 at hv
      simp [hv] at hneg
    rw [← LinearMap.finrank_range_of_inj hi]
    apply bound _ inferInstance
    · rintro _ ⟨v,rfl⟩
      exact (r (path v.val)).property
    rintro _ ⟨v,rfl⟩ hn
    have hv : v.val ≠ 0 := by
      intro h
      apply hn
      change R v.val = 0
      simp [h]
    exact neg_pos.mp (hu _ v.property hv)
  obtain ⟨g,hg⟩ := nonnegative_kernel H ⟨fun x y => hf.eq (R x) (R y)⟩
  refine ⟨_,hn,g,fun v hv => ?_⟩
  rw [hr]
  exact le_add_of_nonneg_left (hg v hv)

end DrumProof.Phase
