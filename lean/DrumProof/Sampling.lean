-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FiniteActivation
public import DrumProof.SliceVolume
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory Filter Real
open scoped ENNReal

theorem sample_interval {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (hab : a < b)
    {ok : ℝ → Prop} (h : ∀ᵐ t, ok t) :
    ∃ t ∈ Ioo a b, ok t ∧ (b-a)*f t ≤ ∫ x in a..b, f x := by
  have hpos : volume (Ioo a b) ≠ 0 := (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hab)).ne'
  have hs := measure_le_setAverage_pos hpos (by simp) (hf.integrableOn (s := Ioo a b))
  obtain ⟨x,hx,hg⟩ : ∃ x ∈ {x ∈ Ioo a b | f x ≤ (⨍ t in Ioo a b, f t)}, ok x := by
    by_contra! he
    exact hs.ne' (measure_mono_null (fun x hx => show ¬ok x from he x hx) (ae_iff.mp h))
  refine ⟨x,hx.1,hg,?_⟩
  have hm := hx.2
  rw [setAverage_eq,volume_real_Ioo_of_le hab.le,smul_eq_mul,inv_mul_eq_div] at hm
  rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
  exact (le_div_iff₀' (sub_pos.mpr hab)).mp hm

/-- Choose one representative on each open interval. All representatives can be
chosen outside a prescribed null set, even if the integrand has either sign. -/
theorem sample_mesh {f : ℝ → ℝ} (hf : Integrable f) {n : ℕ} (a : ℕ → ℝ)
    (hstep : ∀ i < n, a i < a (i+1)) (hout : ∀ t ∉ Ioc (a 0) (a n), 0 ≤ f t)
    {ok : ℝ → Prop} (h : ∀ᵐ t, ok t) :
    ∃ x : ℕ → ℝ, (∀ i < n, x i ∈ Ioo (a i) (a (i+1)) ∧ ok (x i)) ∧
      (∑ i ∈ Finset.range n, (a (i+1)-a i)*f (x i)) ≤ ∫ t, f t := by
  have choose_one (i : ℕ) : ∃ t, i < n → t ∈ Ioo (a i) (a (i+1)) ∧ ok t ∧
      (a (i+1)-a i)*f t ≤ ∫ y in a i..a (i+1), f y := by
    by_cases hi : i < n
    · obtain ⟨t,ht,ho,hb⟩ := sample_interval hf (hstep i hi) h
      exact ⟨t,fun _ => ⟨ht,ho,hb⟩⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose x hx using choose_one
  refine ⟨x,fun i hi => ⟨(hx i hi).1,(hx i hi).2.1⟩,?_⟩
  have ha : ∀ j ≤ n, a 0 ≤ a j := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans (hstep j hj).le
  refine (Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => (hx i (Finset.mem_range.mp hi)).2.2)).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) (fun _ _ => hf.intervalIntegrable),
    intervalIntegral.integral_of_le (ha n le_rfl)]
  have hcomp : 0 ≤ ∫ t in (Ioc (a 0) (a n))ᶜ, f t :=
    setIntegral_nonneg measurableSet_Ioc.compl hout
  exact (le_add_of_nonneg_right hcomp).trans_eq (integral_add_compl measurableSet_Ioc hf)

variable {d : ℕ} {F : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e} {A : Index d → Set ℝ}

def activeCount (A : Index d → Set ℝ) (t : ℝ) := ∑' j, (A j).indicator (1 : ℝ → ℝ) t

theorem activeCount_integrable (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hm : ∀ j, MeasurableSet (A j))
    (hs : ∀ j, A j ⊆ active F f H α j) : Integrable (activeCount A) := by
  classical
  let S := (finite_active hb he hH ha f).toFinset
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hint (j) : Integrable ((A j).indicator (1 : ℝ → ℝ)) := by
    have hf : volume (A j) ≠ ⊤ :=
      measure_ne_top_of_subset ((hs j).trans (active_inside hR he hH ha f j)) (by simp)
    exact (integrableOn_const hf (C := (1:ℝ))).integrable_indicator (hm j)
  have heq : activeCount A = fun t => ∑ j ∈ S, (A j).indicator 1 t := by
    funext t
    apply tsum_eq_sum
    intro j hj
    exact indicator_of_notMem (fun ht => hj ((finite_active hb he hH ha f).mem_toFinset.mpr
      ⟨t,hs j ht⟩)) _
  rw [heq]
  exact integrable_finsetSum S (fun j _ => hint j)

def majorant (F : Set (E d)) {e : E d} (f : Frame e) (H : ℝ) (A : Index d → Set ℝ)
    (gain charge : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  π * weyl d * vol (sectionAt F f t) - gain * activeCount A t +
    charge * activeCount (partialTimes F f H A) t + p t

theorem majorant_integral (hF : Drum F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hA : Activation F f H α A)
    (gain charge : ℝ) {p : ℝ → ℝ} (hp : Integrable p) :
    Integrable (majorant F f H A gain charge p) ∧
    (∫ t, majorant F f H A gain charge p t) = π*weyl d*vol F - gain * duration A +
      charge * duration (partialTimes F f H A) + ∫ t, p t := by
  obtain ⟨hi,heq,_⟩ := Slice.section_volume hF he f
  have h₁ := hi.const_mul (π*weyl d)
  have h₂ := (activeCount_integrable hb he hH ha
    (fun j => (hA j).1.measurableSet) hA.subset).const_mul gain
  have h₃ : Integrable (fun t => charge * activeCount (partialTimes F f H A) t) := by
    apply Integrable.const_mul
    apply activeCount_integrable hb he hH ha (f := f)
    · exact fun j => (hA j).1.measurableSet.diff
        (active_open hF.1 f hH (by norm_num : (0:ℝ)<1/2) j).measurableSet
    exact fun j => sdiff_subset.trans (hA.subset j)
  refine ⟨((h₁.sub h₂).add h₃).add hp,?_⟩
  unfold majorant
  have h₄ : Integrable (fun t => π * weyl d * vol (sectionAt F f t) -
      gain * activeCount A t) := h₁.sub h₂
  have h₅ : Integrable (fun t => π * weyl d * vol (sectionAt F f t) -
      gain * activeCount A t + charge * activeCount (partialTimes F f H A) t) := h₄.add h₃
  rw [integral_add h₅ hp,integral_add h₄ h₃,integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,heq]
  rfl

end DrumProof.Grid
