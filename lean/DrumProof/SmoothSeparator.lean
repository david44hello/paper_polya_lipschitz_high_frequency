-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric Filter
open scoped ContDiff Convolution Topology Pointwise

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)} {f g : E m → ℝ}

private theorem separator_pd (hf : LocallyIntegrable f volume) (hg : g ∈ testFunctions S)
    (i : Fin m) : pd i (f ⋆ g) = f ⋆ (pd i g) := by
  funext x
  unfold pd
  rw [(hg.2.1.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hf (hg.1.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hf (hg.2.1.fderiv ℝ)
    (hg.1.continuous_fderiv (by simp)) x (EuclideanSpace.single i 1)

private theorem separator_le (hf : ∀ x, |f x| ≤ 1) (hg : g ∈ testFunctions S) (x : E m) :
    |(f ⋆ g) x| ≤ ∫ t, ‖g t‖ := by
  rw [convolution_lsmul_swap, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).norm
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _)

private theorem separator_bounds (hg : g ∈ testFunctions S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E m → ℝ, LocallyIntegrable f volume → (∀ x, |f x| ≤ 1) →
      (∀ x, |lap (f ⋆ g) x| ≤ C) ∧ ∀ i x, |pd i (f ⋆ g) x| ≤ C := by
  let D := fun k : E m → ℝ => ∫ t, ‖k t‖
  let P := ∑ i, D (pd i g)
  let Q := ∑ i, D (pd i (pd i g))
  refine ⟨max 1 (max Q P), le_max_left _ _, ?_⟩
  intro f hf h1
  constructor
  · intro x
    rw [lap, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((le_max_left Q P).trans (le_max_right 1 _)))
    apply Finset.sum_le_sum
    intro i _
    rw [separator_pd hf hg i, separator_pd hf (partial_test hg i) i]
    exact separator_le h1 (partial_test (partial_test hg i) i) x
  · intro i x
    rw [separator_pd hf hg i]
    refine (separator_le h1 (partial_test hg i) x).trans (le_trans ?_
      ((le_max_right Q P).trans (le_max_right 1 _)))
    exact Finset.single_le_sum (f := fun j => D (pd j g))
      (fun j _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)

private theorem separator_support {A : Set (E m)}
    (hf : Function.support f ⊆ thickening (1/2) A)
    (hg : Function.support g ⊆ ball 0 (1/4)) :
    tsupport (f ⋆ g) ⊆ cthickening (3/4) A := by
  apply Subset.trans _ (closure_thickening_subset_cthickening _ _)
  apply closure_mono
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp
    (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  obtain ⟨a, ha, hya⟩ := mem_thickening_iff.mp (hf hy)
  refine mem_thickening_iff.mpr ⟨a, ha, (dist_triangle _ y _).trans_lt ?_⟩
  have hz' := mem_ball.mp (hg hz)
  rw [dist_zero_right] at hz'
  rw [dist_eq_norm_sub (y + z) y, add_sub_cancel_left]
  linarith only [hz', hya]

private theorem separator_one {A : Set (E m)}
    (hf : ∀ y ∈ thickening (1/2) A, f y = 1)
    (hg : Function.support g ⊆ ball 0 (1/4)) (hint : (∫ t, g t) = 1)
    (x : E m) (hx : x ∈ A) : ∀ᶠ y in 𝓝 x, (f ⋆ g) y = 1 := by
  filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1/4 by norm_num)] with y hy
  rw [convolution_lsmul_swap]
  refine Eq.trans (integral_congr_ae ?_) hint
  filter_upwards with t
  by_cases ht : g t = 0
  · simp [ht]
  have ht' := mem_ball.mp (hg ht)
  rw [dist_zero_right] at ht'
  have hyt : y - t ∈ thickening (1/2) A := by
    refine mem_thickening_iff.mpr ⟨x, hx, (dist_triangle _ y _).trans_lt ?_⟩
    rw [dist_comm (y - t) y, dist_eq_norm_sub y (y - t), sub_sub_cancel]
    linarith only [ht', mem_ball.mp hy]
  rw [hf _ hyt, one_smul]

/-- A smooth cutoff on a unit buffer, with bounds depending only on the dimension.
Only the open thickening used inside the convolution needs to be measurable. -/
theorem smooth_separator (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B : Set (E m), Bornology.IsBounded A →
      (∀ x ∈ A, ball x 1 ⊆ B) →
      ∃ u : E m → ℝ, u ∈ testFunctions B ∧ (∀ x ∈ A, ∀ᶠ y in 𝓝 x, u y = 1) ∧
        (∀ x, |u x| ≤ 1) ∧ (∀ x, |lap u x| ≤ C) ∧ ∀ i x, |pd i u x| ≤ C := by
  let b : ContDiffBump (0 : E m) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  let g := b.normed volume
  have hg : g ∈ testFunctions univ :=
    ⟨b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩
  have hgs : Function.support g ⊆ ball 0 (1/4) :=
    (b.support_normed_eq (μ := volume)).subset
  have hgi : (∫ t, g t) = 1 := b.integral_normed
  obtain ⟨C, hC, hbounds⟩ := separator_bounds hg
  refine ⟨C, hC, ?_⟩
  intro A B hA hB
  let T := thickening (1/2) A
  let f := T.indicator (fun _ => (1 : ℝ))
  have hf : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator isOpen_thickening.measurableSet
  have hf1 : ∀ y ∈ T, f y = 1 := fun _ hy => indicator_of_mem hy _
  have hf0 : ∀ y ∉ T, f y = 0 := fun _ hy => indicator_of_notMem hy _
  have hfs : Function.support f ⊆ T := fun y hy => by_contra fun h => hy (hf0 y h)
  have hfabs : ∀ y, |f y| ≤ 1 := by
    intro y
    by_cases h : y ∈ T
    · simp [hf1 y h]
    · simp [hf0 y h]
  have hs := separator_support hfs hgs
  refine ⟨f ⋆ g, ⟨?_, ?_, ?_⟩, separator_one hf1 hgs hgi, ?_, hbounds f hf hfabs⟩
  · exact hg.2.1.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg.1
  · exact isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hA.cthickening.subset hs)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' zero_lt_one (by norm_num : (3 : ℝ)/4 < 1) A (hs hy))
    exact hB x hx (mem_ball.mpr hxy)
  · intro x
    refine (separator_le hfabs hg x).trans (le_of_eq ?_)
    refine Eq.trans (integral_congr_ae ?_) hgi
    filter_upwards with t
    exact Real.norm_of_nonneg (b.nonneg_normed t)

end DrumProof.Grid.Frequency
