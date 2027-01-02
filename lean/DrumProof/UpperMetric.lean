-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)} (J : ℝ)

def shell (m : ℕ) (J : ℝ) : Set (E m) := {x | 1 < kin x ∧ kin x ≤ J^2}

theorem shell_meas (m : ℕ) : MeasurableSet (shell m J) := by
  have hm : Measurable (kin (d := m)) := by unfold kin; fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem shellMem (u : FourierSpace m) : MemLp ((shell m J).indicator u) 2 :=
  (Lp.memLp u).indicator (shell_meas J m).nullMeasurableSet

def upperMap (m : ℕ) : FourierSpace m →ₗ[ℝ] FourierSpace m where
  toFun v := (shellMem J v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(shellMem J (v+w)).coeFn_toLp,Lp.coeFn_add v w,
      Lp.coeFn_add ((shellMem J v).toLp _) ((shellMem J w).toLp _),
      (shellMem J v).coeFn_toLp,(shellMem J w).coeFn_toLp] with ξ h h' hv hw hz
    rw [h,hv,Pi.add_apply,hw,hz]
    by_cases hξ : ξ ∈ shell m J
    · rw [indicator_of_mem hξ,indicator_of_mem hξ,indicator_of_mem hξ,h',Pi.add_apply]
    rw [indicator_of_notMem hξ,indicator_of_notMem hξ,indicator_of_notMem hξ,add_zero]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(shellMem J (c • u)).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((shellMem J u).toLp _),(shellMem J u).coeFn_toLp] with ξ h h' hv hw
    rw [RingHom.id_apply,h,hv,Pi.smul_apply,hw]
    by_cases hξ : ξ ∈ shell m J
    · rw [indicator_of_mem hξ,indicator_of_mem hξ,h',Pi.smul_apply]
    rw [indicator_of_notMem hξ,indicator_of_notMem hξ,smul_zero]

theorem upper_ae (u : FourierSpace m) :
    ⇑(upperMap J m u) =ᵐ[volume] (shell m J).indicator u := (shellMem J u).coeFn_toLp

theorem upper_symm (m : ℕ) : (upperMap J m).IsSymmetric := by
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [upper_ae J u,upper_ae J v] with ξ h h'
  rw [h,h']
  by_cases hξ : ξ ∈ shell m J
  · rw [indicator_of_mem hξ,indicator_of_mem hξ]
  rw [indicator_of_notMem hξ,indicator_of_notMem hξ,inner_zero_left,inner_zero_right]

theorem upper_idem (u : FourierSpace m) : upperMap J m (upperMap J m u) = upperMap J m u := by
  apply Lp.ext
  filter_upwards [upper_ae J (upperMap J m u),upper_ae J u] with ξ h h'
  rw [h]
  by_cases hξ : ξ ∈ shell m J
  · rw [indicator_of_mem hξ]
  rw [indicator_of_notMem hξ,h',indicator_of_notMem hξ]

theorem upper_bound (u : FourierSpace m) : ‖upperMap J m u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [upper_ae J u] with ξ h
  rw [h]
  by_cases hξ : ξ ∈ shell m J
  · rw [indicator_of_mem hξ]
  rw [indicator_of_notMem hξ,norm_zero]
  exact norm_nonneg _

theorem upper_root (u : FourierSpace m) : upperMap J m (root m u) = 0 := by
  apply Lp.ext
  filter_upwards [upper_ae J (root m u),root_ae u,Lp.coeFn_zero ℂ 2
    (volume : Measure (E m))] with ξ h h' hz
  rw [hz,h]
  by_cases hξ : ξ ∈ shell m J
  · have ho : 1 < kin ξ := hξ.1
    have he : symbol ξ = 0 := by
      unfold symbol f
      rw [max_eq_right (by linarith),Real.sqrt_zero,Real.sqrt_zero]
    rw [indicator_of_mem hξ,h',he,zero_smul]
    rfl
  rw [indicator_of_notMem hξ]
  rfl

variable (hS : MeasurableSet S)

def bandOp : sectionSpace hS →ₗ[ℝ] sectionSpace hS := (sectionMetric hS).cut (upperMap J m)

theorem band_symm : (bandOp J hS).IsSymmetric :=
  (sectionMetric hS).cut_symm (upper_symm _ _)

theorem band_contract (v) : ‖bandOp J hS v‖ ≤ ‖v‖ :=
  ((sectionMetric hS).restriction _).trans
    ((upper_bound J _).trans_eq ((sectionMetric hS).norm_ext v))

theorem band_value (v) :
    ⟪bandOp J hS v,v⟫_ℝ = ‖upperMap J m ((sectionMetric hS).J v)‖^2 := by
  rw [bandOp,Barrier.Compression.cut_pair,← real_inner_self_eq_norm_sq,
    ← upper_symm J m _ _,upper_idem]

theorem band_positive (v) : 0 ≤ ⟪bandOp J hS v,v⟫_ℝ := by
  rw [band_value]
  exact sq_nonneg _

end DrumProof.Grid.Frequency
