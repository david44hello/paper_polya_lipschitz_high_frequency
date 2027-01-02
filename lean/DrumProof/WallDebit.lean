-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialDebit
public import DrumProof.PenaltyMeasure
public import DrumProof.WallForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {d : ℕ} {e : E d} {F Z : Set (E d)} {M γ b J : ℝ}

/-- Charge the middle band at rate b while retaining the kinetic rate γ. -/
theorem wall_debit [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) {ν : Measure (E d)} [IsFiniteMeasure ν]
    {V : Submodule ℝ (E d → ℝ)} (hv : Negative F Z M V)
    (hg : 0 < γ) (hb : 0 < b) (hm : 0 < M) (hj : √2 ≤ J)
    (hcut : 3*M ≤ γ*(J^2-1)) :
    ∃ n : ℕ, π*n ≤ potentialRate d M γ J * vol Z + (b/γ)*maskRate d * ν.real univ ∧
      ∃ D : V →ₗ[ℝ] (Fin n → ℝ), ∀ v, D v = 0 →
        energy v.val - mass v.val - γ*(axialKinetic e J v.val + transverseExcess e v.val)
          + b * (∫ y, (portion (ringCylinder e (√2)) v.val y)^2 ∂ν)
          - 3*M * (∫ y in Z, (portion (belowCylinder e) v.val y)^2) ≤
        energy v.val - mass v.val - M * (∫ y in Z ∩ F, v.val y ^ 2) := by
  have hf : volume Z ≠ ⊤ := hz.isBounded.measure_lt_top.ne
  let σ : Measure (E d) := volume.restrict (Z ∩ F)
  have hσ : σ ≤ volume := Measure.restrict_le_self
  have hh : volume (Z ∩ F) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  let _ : IsFiniteMeasure σ := ⟨by unfold σ; rw [Measure.restrict_apply_univ]; exact hh.lt_top⟩
  let _ := hv.1
  have hs : 1 ≤ √(2:ℝ) := by norm_num
  obtain ⟨n,hn,D,hD⟩ := trial_conditions (ν := ν) f he hσ hv.2.1 hs hj hg hb hm hcut
  have hd : σ.real univ ≤ vol Z := by
    change (volume.restrict (Z ∩ F)).real univ ≤ _
    rw [Measure.real,Measure.restrict_apply_univ]
    exact measureReal_mono inter_subset_left hf
  have h₀ : 0 ≤ potentialRate d M γ J := by unfold potentialRate; positivity
  have hp : 0 ≤ (b/γ) * ν.real univ := mul_nonneg (div_pos hb hg).le measureReal_nonneg
  rw [show 2*b*(jointPrice d (√2) * ν.real univ) =
      2*γ*(jointPrice d (√2) * ((b/γ) * ν.real univ)) by field_simp] at hn
  have hc := debit_bound hp measureReal_nonneg le_rfl hm hg hn
  rw [mul_left_comm (maskRate d), ← mul_assoc (b/γ)] at hc
  refine ⟨n,hc.trans (add_le_add (mul_le_mul_of_nonneg_left hd h₀) le_rfl),D,?_⟩
  intro v h
  have hk := hD v h
  unfold retainedBound at hk
  have hm' : σ ≤ volume.restrict Z := Measure.restrict_mono inter_subset_left le_rfl
  have hi := integral_mono_measure hm' (Eventually.of_forall fun _ => sq_nonneg _)
    (portion_energy (hv.2.1 v.property) (below_meas e)).1.integrableOn
  unfold σ at hk hi
  linarith only [hk,mul_le_mul_of_nonneg_left hi hm.le]

/-- Push a fixed transverse measure along a single axial interval. -/
def intervalPush (f : Frame e) (l s : ℝ) (ν : Measure (E (d-1))) : Measure (E d) :=
  Measure.map f.point ((volume.restrict (Ioc l s)).prod ν)

variable (f : Frame e) {l s : ℝ} (ν : Measure (E (d-1))) [IsFiniteMeasure ν]

instance intervalPush_finite : IsFiniteMeasure (intervalPush f l s ν) :=
  Measure.isFiniteMeasure_map _ _

theorem intervalPush_total (hl : l < s) :
    IsFiniteMeasure (intervalPush f l s ν) ∧
      (intervalPush f l s ν).real univ = (s-l) * ν.real univ := by
  refine ⟨inferInstance,?_⟩
  rw [Measure.real,intervalPush,Measure.map_apply f.continuous_point.measurable MeasurableSet.univ,
    preimage_univ,← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Ioc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le)]
  rfl

variable {u : E d → ℝ}

/-- The middle-band charge on the pushed measure is the integral of the
section penalties, including when the transverse measure is singular. -/
theorem intervalPush_penalty (he : ‖e‖ = 1) (hu : u ∈ testFunctions F) (b : ℝ) (l s : ℝ) :
    IntegrableOn (fun t => wallPenalty b ν (sectionFn f u t)) (Ioc l s) ∧
      b * (∫ z, portion (ringCylinder e (√2)) u z ^ 2 ∂intervalPush f l s ν) =
        ∫ t in Ioc l s, wallPenalty b ν (sectionFn f u t) := by
  have hd : 1 ≤ d := by
    by_contra! h
    have h0 : d = 0 := by omega
    subst d
    have : e = 0 := Subsingleton.elim _ _
    simp [this] at he
  let g := fun z => portion (ringCylinder e (√2)) u z ^ 2
  have hc : Continuous g := (portion_continuous hu (ring_meas e (√2))).pow 2
  have hi : Integrable g (intervalPush f l s ν) := portion_square hu (ring_meas e (√2)) _
  unfold intervalPush at hi ⊢
  have hj := hi.comp_measurable f.continuous_point.measurable
  simp_rw [wallPenalty,← middle_axis hd f he hu]
  refine ⟨hj.integral_prod_left.const_mul b,?_⟩
  rw [integral_map f.continuous_point.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_const_mul]
  exact congrArg (b * ·) (integral_prod (g ∘ f.point) hj)

theorem intervalPush_integrable (he : ‖e‖ = 1) (hu : u ∈ testFunctions F) (b : ℝ) (l s : ℝ) :
    IntegrableOn (fun t => wallPenalty b ν (sectionFn f u t)) (Ioc l s) :=
  (intervalPush_penalty f ν he hu b l s).1

theorem intervalPush_integral (he : ‖e‖ = 1) (hu : u ∈ testFunctions F) (b : ℝ) (l s : ℝ) :
    (∫ z, b * portion (ringCylinder e (√2)) u z ^ 2 ∂intervalPush f l s ν) =
      ∫ t in Ioc l s, wallPenalty b ν (sectionFn f u t) := by
  rw [integral_const_mul]
  exact (intervalPush_penalty f ν he hu b l s).2

end DrumProof.Grid.Frequency
