-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SmoothSeparator
public import DrumProof.DistanceCut
public import DrumProof.CutoffEnergy
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Real Metric Filter
open scoped ContDiff Topology Pointwise InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {η : ℝ} {D S : Set (E m)} {u θ : E m → ℝ}

private theorem wall_gradient_bound {M : ℝ} (hp : ∀ i x, |pd i u x| ≤ M) (x : E m) :
    ‖gradient u x‖ ≤ √((m : ℝ) * M ^ 2) := by
  have he (i : Fin m) : pd i u x = gradient u x i := by
    rw [pd, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin m, M ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← he, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp i x) 2
    _ = _ := by simp

/-- Scaling the unit separator gives a uniform gradient bound at any positive radius. -/
theorem smooth_separator_scaled (m : ℕ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K D : Set (E m), Bornology.IsBounded K → thickening η K ⊆ D →
      ∃ u : E m → ℝ, u ∈ testFunctions D ∧ (∀ x ∈ K, u x = 1) ∧
        (∀ x, |u x| ≤ 1) ∧ ∀ x, ‖gradient u x‖ ≤ C := by
  obtain ⟨M, _, hsep⟩ := smooth_separator m
  refine ⟨η⁻¹ * √((m : ℝ) * M ^ 2), by positivity, ?_⟩
  intro K D hK hD
  let A := (fun x : E m => η⁻¹ • x) '' K
  let B := {y : E m | η • y ∈ D}
  have hA : Bornology.IsBounded A := hK.smul₀ η⁻¹
  have hB : ∀ y ∈ A, ball y 1 ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩ y hy
    apply hD
    refine mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    calc
      dist (η • y) x = dist (η • y) (η • η⁻¹ • x) := by rw [smul_inv_smul₀ hη.ne']
      _ = η * dist y (η⁻¹ • x) := by rw [dist_smul₀, Real.norm_of_nonneg hη.le]
      _ < η * 1 := mul_lt_mul_of_pos_left (mem_ball.mp hy) hη
      _ = η := mul_one _
  obtain ⟨v, hv, hv1, hvabs, _, hp⟩ := hsep A B hA hB
  have hs : ContDiff ℝ ∞ (fun x : E m => η⁻¹ • x) :=
    (contDiff_const (c := η⁻¹)).smul contDiff_id
  refine ⟨fun x => v (η⁻¹ • x), ⟨hv.1.comp hs, hv.2.1.comp_smul (inv_ne_zero hη.ne'), ?_⟩,
    fun x hx => (hv1 _ ⟨x, hx, rfl⟩).self_of_nhds, fun x => hvabs _, ?_⟩
  · intro x hx
    have ht : η • η⁻¹ • x ∈ D := hv.2.2 (tsupport_comp_subset_preimage v hs.continuous hx)
    rwa [smul_inv_smul₀ hη.ne'] at ht
  · intro x
    have hd := wall_gradient_bound hp (η⁻¹ • x)
    rw [gradient, LinearIsometryEquiv.norm_map] at hd ⊢
    rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hη.le)

private theorem wall_angle_gradient (hu : ContDiff ℝ ∞ u) (x : E m) (hx : |u x| ≤ 1) :
    ‖gradient (fun y => π / 2 * (1 - u y ^ 2)) x‖ ≤ π * ‖gradient u x‖ := by
  have hd := (hu.differentiable (by simp) x).hasFDerivAt
  have hθ := ((hd.pow 2).const_sub 1).const_mul (π / 2)
  have h2 : ‖(2 : ℕ) • u x ^ (2 - 1 : ℕ)‖ ≤ (2 : ℝ) := by
    norm_num [nsmul_eq_mul, Real.norm_eq_abs, abs_mul]
    linarith only [hx]
  simp only [gradient, LinearIsometryEquiv.norm_map, hθ.fderiv, norm_smul, norm_neg]
  rw [Real.norm_of_nonneg (show 0 ≤ π / 2 by positivity)]
  calc
    _ ≤ π / 2 * (2 * ‖fderiv ℝ u x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- A smooth angle with a uniform gradient bound, zero on the core and with
the closed support of its cosine inside the prescribed buffer domain. -/
theorem smooth_wall_cut (m : ℕ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K D : Set (E m), Bornology.IsBounded K → thickening η K ⊆ D →
      ∃ θ : E m → ℝ, ContDiff ℝ ∞ θ ∧
        (∀ x, 0 ≤ θ x ∧ θ x ≤ π / 2 ∧ ‖gradient θ x‖ ≤ C) ∧
        (∀ x ∈ K, θ x = 0) ∧ tsupport (fun x => cos (θ x)) ⊆ D := by
  obtain ⟨M, hM, hsep⟩ := smooth_separator_scaled m hη
  refine ⟨π * M, mul_nonneg pi_pos.le hM, ?_⟩
  intro K D hK hD
  obtain ⟨u, hu, h1, habs, hd⟩ := hsep K D hK hD
  refine ⟨fun x => π / 2 * (1 - u x ^ 2), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const (c := π / 2)).mul ((contDiff_const (c := (1 : ℝ))).sub (hu.1.pow 2))
  · intro x
    have hs : u x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (habs x) 2
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hs),
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _)),
      (wall_angle_gradient hu.1 x (habs x)).trans (mul_le_mul_of_nonneg_left (hd x) pi_pos.le)⟩
  · intro x hx
    simp [h1 x hx]
  · apply Subset.trans _ hu.2.2
    apply closure_mono
    intro x hx
    change u x ≠ 0
    intro hz
    apply hx
    simp [hz, cos_pi_div_two]

/-- The source test function can be supported in any set. The cosine controls
the target support and the source function supplies compactness. -/
theorem clipped_test (hθ : ContDiff ℝ ∞ θ) (hs : tsupport (fun x => cos (θ x)) ⊆ D)
    (hu : u ∈ testFunctions S) : Barrier.clipped θ u ∈ testFunctions D :=
  ⟨hθ.cos.mul hu.1, hu.2.1.mul_left, tsupport_mul_subset_left.trans hs⟩

end DrumProof.Grid.Frequency
