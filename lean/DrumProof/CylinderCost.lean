-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialEnergy
public import DrumProof.CylinderTransport
public import DrumProof.CylinderLinear
public import DrumProof.CylinderDecomposition
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J j γ b M : ℝ}

theorem transported_energy (f : Frame e) (he : ‖e‖ = 1) (hJ : 1 ≤ J)
    (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => joint ξ * ‖axialWave f u ξ‖^2) (upperMeasure volume J) ∧
    upperEnergy volume J (axialWave f u) + beyondExcess e J u =
      axialKinetic e J u + transverseExcess e u := by
  let g := fun ξ : E d => (‖ξ‖^2-1) * ‖amplitude u ξ‖^2
  have heq : (fun ξ => joint ξ * ‖axialWave f u ξ‖^2) = g ∘ orient f := by
    funext ξ
    simp only [Function.comp_apply,g,orient_norm f he,axialWave,joint,add_sub_assoc]
  have hm := orient_restrict f he hJ
  constructor
  · rw [heq]
    exact hm.integrable_comp_of_integrable (bulk_integrable hu).integrableOn
  rw [upperEnergy,heq]
  exact (congrArg (· + beyondExcess e J u)
    (hm.integral_comp (orient_embed f he) g)).trans (axial_energy_split he hu hJ)

def jointPrice (d : ℕ) (J : ℝ) :=
  upperCost (volume : Measure (E (d-1))) (normal d) J

def retainedBound (e : E d) (ν σ : Measure (E d)) (γ b M j J : ℝ) (u : E d → ℝ) :=
  b * (∫ y, (portion (ringCylinder e j) u y)^2 ∂ν) +
    M * (∫ y, u y ^ 2 ∂σ) ≤
  γ * (axialKinetic e J u + transverseExcess e u) +
    3*M * (∫ y, (portion (belowCylinder e) u y)^2 ∂σ)

/-- Restrict a finite family of actual smooth trials using both upper-band
outputs at once. The finite penalty measure need not have a density. -/
theorem cylinder_conditions [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    {ν σ : Measure (E d)} [IsFiniteMeasure ν] [IsFiniteMeasure σ] (hs : σ ≤ volume)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗ[ℝ] (E d → ℝ)) (hu : ∀ v, U v ∈ testFunctions S)
    (hj : 1 ≤ j) (hJ : j ≤ J) (hg : 0 < γ) (hb : 0 < b) (hm : 0 < M)
    (hcut : 3*M ≤ γ*(J^2-1)) :
    ∃ n : ℕ, γ*n ≤ 2*b*(jointPrice d j * ν.real univ) +
        6*M*(jointPrice d J * σ.real univ) ∧
      ∃ D : H →ₗ[ℝ] (Fin n → ℝ), ∀ v, D v = 0 → retainedBound e ν σ γ b M j J (U v) := by
  obtain ⟨G,hG⟩ := trial_linear U hu
  let g : H →ₗ[ℝ] (E (d-1) × ℝ) → ℂ := {
    toFun v := G v ∘ orient f
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }
  have ge (v : H) : g v = axialWave f (U v) :=
    congrArg (· ∘ orient f) (hG v)
  have hj' := hj.trans hJ
  have ht (y : E d) : Measurable (axialPhase f y) :=
    ((orient_continuous f).inner continuous_const).measurable
  have hc (ξ : E (d-1) × ℝ) : Continuous fun y => axialPhase f y ξ :=
    continuous_const.inner continuous_id
  have ha (v : H) : AEStronglyMeasurable (g v) (upperMeasure volume J) := by
    rw [ge]
    exact ((amplitude_continuous (hu v)).comp (orient_continuous f)).aestronglyMeasurable
  have hk (v : H) : Integrable (fun ξ => joint ξ * ‖g v ξ‖^2) (upperMeasure volume J) := by
    rw [ge]
    exact (transported_energy f he hj' (hu v)).1
  obtain ⟨L,hL⟩ := portion_map U hu hs (below_meas e)
  obtain ⟨T,hT⟩ := portion_map U hu hs (beyond_meas e J)
  have hde (v) : ∀ᵐ y ∂σ, L v y + upperOutput volume (normal d) J (axialPhase f) (g v) y +
      T v y = U v y := by
    filter_upwards [(hL v).1,(hT v).1] with y hy hy'
    rw [hy,hy',ge,ring_output f he hj' (hu v)]
    exact split_cylinder e hj' (hu v) y
  have hhigh (v) : (J^2-1) * ‖T v‖^2 ≤ beyondExcess e J (U v) := by
    rw [(hT v).2]
    exact cylinder_tail e hj' (hu v) hs
  obtain ⟨n,hn,D,hD⟩ := joint_restriction (ν := ν) (normal d) hj hJ ht hc ha hk L T
    (fun v => U v) (fun v => beyondExcess e J (U v)) (fun _ => 0)
    hde hg hb hm hcut hhigh
  refine ⟨n,hn,D,?_⟩
  intro v hv
  have h := hD v hv
  rw [ge,(hL v).2,(transported_energy f he hj' (hu v)).2] at h
  simp_rw [ring_output f he hj (hu v)] at h
  unfold retainedBound
  linarith only [h]

theorem trial_conditions [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    {ν σ : Measure (E d)} [IsFiniteMeasure ν] [IsFiniteMeasure σ] (hs : σ ≤ volume)
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V] (hv : V ≤ testFunctions S)
    (hj : 1 ≤ j) (hJ : j ≤ J) (hg : 0 < γ) (hb : 0 < b) (hm : 0 < M)
    (hcut : 3*M ≤ γ*(J^2-1)) :
    ∃ n : ℕ, γ*n ≤ 2*b*(jointPrice d j * ν.real univ) +
        6*M*(jointPrice d J * σ.real univ) ∧
      ∃ D : V →ₗ[ℝ] (Fin n → ℝ), ∀ v, D v = 0 → retainedBound e ν σ γ b M j J v.val := by
  let L : V ≃ₗ[ℝ] E (Module.finrank ℝ V) := LinearEquiv.ofFinrankEq _ _ (by simp [E])
  let U := V.subtype.comp L.symm.toLinearMap
  obtain ⟨n,hn,D,hD⟩ := cylinder_conditions (ν := ν) f he hs U
    (fun v => hv (L.symm v).property) hj hJ hg hb hm hcut
  refine ⟨n,hn,D.comp L.toLinearMap,fun v h => ?_⟩
  simpa only [U,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,L.symm_apply_apply,
    Submodule.subtype_apply] using hD (L v) h

end DrumProof.Grid.Frequency
