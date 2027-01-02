-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.PacketModulation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace FourierTransform ContDiff

set_option autoImplicit false

/-- Fourier transform of a real representative localized by a real window. -/
def windowFT {m : ℕ} (u : E m → ℝ) (x : RealSpace m) (ξ : E m) :=
  𝓕 (toC (fun t => u t * x t)) ξ

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ}

-- Use the negative phase in Real.fourier_eq' for both real test functions.
private def angle (ξ : E m) : E m →L[ℝ] ℝ := (-2 * π) • innerSL ℝ ξ

private def cosWin (ξ : E m) (u : E m → ℝ) (t : E m) := cos (angle ξ t) * u t
private def sinWin (ξ : E m) (u : E m → ℝ) (t : E m) := sin (angle ξ t) * u t

private theorem cosWin_test (hu : u ∈ testFunctions S) (ξ : E m) :
    cosWin ξ u ∈ testFunctions S :=
  ⟨(angle ξ).contDiff.cos.mul hu.1,hu.2.1.mul_left,tsupport_mul_subset_right.trans hu.2.2⟩

private theorem sinWin_test (hu : u ∈ testFunctions S) (ξ : E m) :
    sinWin ξ u ∈ testFunctions S :=
  ⟨(angle ξ).contDiff.sin.mul hu.1,hu.2.1.mul_left,tsupport_mul_subset_right.trans hu.2.2⟩

private theorem angle_single (ξ : E m) (i : Fin m) :
    angle ξ (EuclideanSpace.single i 1) = -(2 * π * ξ i) := by
  have h : innerSL ℝ ξ (EuclideanSpace.single i 1) = ξ i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  simp only [angle,smul_apply,h,smul_eq_mul,neg_mul]

private theorem pd_cosWin (hu : u ∈ testFunctions S) (ξ : E m) (i : Fin m) :
    pd i (cosWin ξ u) = cosWin ξ (pd i u) + (2 * π * ξ i) • sinWin ξ u := by
  funext t
  have h := (angle ξ).hasFDerivAt.cos.fun_mul
    ((hu.1.differentiable (by simp)).differentiableAt (x := t)).hasFDerivAt
  unfold pd cosWin sinWin
  rw [h.fderiv]
  simp only [add_apply,smul_apply,Pi.add_apply,Pi.smul_apply,angle_single,smul_eq_mul]
  ring

private theorem pd_sinWin (hu : u ∈ testFunctions S) (ξ : E m) (i : Fin m) :
    pd i (sinWin ξ u) = sinWin ξ (pd i u) + (-(2 * π * ξ i)) • cosWin ξ u := by
  funext t
  have h := (angle ξ).hasFDerivAt.sin.fun_mul
    ((hu.1.differentiable (by simp)).differentiableAt (x := t)).hasFDerivAt
  unfold pd cosWin sinWin
  rw [h.fderiv]
  simp only [add_apply,smul_apply,Pi.add_apply,Pi.smul_apply,angle_single,smul_eq_mul]
  ring

private theorem sum_freq_sq (ξ : E m) : ∑ i, (2 * π * ξ i)^2 = kin ξ := by
  simp only [mul_pow,kin,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]

private theorem packet_cosWin (hu : u ∈ testFunctions S) (ξ t : E m) :
    packetFn (cosWin ξ u) t = (1-kin ξ) * cosWin ξ u t + cosWin ξ (lap u) t +
      ∑ i, 2 * (2 * π * ξ i) * sinWin ξ (pd i u) t := by
  have h (i : Fin m) :
      pd i (pd i (cosWin ξ u)) t = cos (angle ξ t) * pd i (pd i u) t -
        (2 * π * ξ i)^2 * cosWin ξ u t + 2 * (2 * π * ξ i) * sinWin ξ (pd i u) t := by
    rw [pd_cosWin hu,pd_add (cosWin_test (partial_test hu i) ξ) (sinWin_test hu ξ),
      pd_cosWin (partial_test hu i),pd_sinWin hu]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cosWin,sinWin]
    ring
  simp only [packetFn,Pi.add_apply,lap,Finset.sum_apply,h,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_freq_sq]
  unfold cosWin
  rw [Finset.sum_apply]
  ring

private theorem packet_sinWin (hu : u ∈ testFunctions S) (ξ t : E m) :
    packetFn (sinWin ξ u) t = (1-kin ξ) * sinWin ξ u t + sinWin ξ (lap u) t +
      ∑ i, -(2 * (2 * π * ξ i)) * cosWin ξ (pd i u) t := by
  have h (i : Fin m) :
      pd i (pd i (sinWin ξ u)) t = sin (angle ξ t) * pd i (pd i u) t -
        (2 * π * ξ i)^2 * sinWin ξ u t + -(2 * (2 * π * ξ i)) * cosWin ξ (pd i u) t := by
    rw [pd_sinWin hu,pd_add (sinWin_test (partial_test hu i) ξ) (cosWin_test hu ξ),
      pd_sinWin (partial_test hu i),pd_cosWin hu]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cosWin,sinWin]
    ring
  simp only [packetFn,Pi.add_apply,lap,Finset.sum_apply,h,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_freq_sq]
  unfold sinWin
  rw [Finset.sum_apply]
  ring

private theorem window_integrable (hu : u ∈ testFunctions S) (x : RealSpace m) :
    Integrable (fun t => u t * x t) :=
  (hu.1.continuous.memLp_of_hasCompactSupport (p := 2) hu.2.1).integrable_mul (Lp.memLp x)

private theorem window_parts (hu : u ∈ testFunctions S) (x : RealSpace m) (ξ : E m) :
    windowFT u x ξ = (l2Inner (cosWin ξ u) x : ℂ) +
      (l2Inner (sinWin ξ u) x : ℂ) * Complex.I := by
  have hi {v : E m → ℝ} (hv : v ∈ testFunctions S) :
      Integrable (fun t => (↑(v t * x t) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (window_integrable hv x)
  rw [windowFT,Real.fourier_eq',l2Inner,l2Inner,← integral_complex_ofReal,
    ← integral_complex_ofReal,← integral_mul_const,
    ← integral_add (hi (cosWin_test hu ξ)) ((hi (sinWin_test hu ξ)).mul_const _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have he : -2 * π * ⟪t,ξ⟫_ℝ = angle ξ t := by
    rw [real_inner_comm]
    rfl
  dsimp only
  rw [he,Complex.exp_ofReal_mul_I,smul_eq_mul]
  simp only [toC,cosWin,sinWin,Complex.ofReal_mul]
  ring

private theorem test_pair (hu : u ∈ testFunctions S) (x : RealSpace m) :
    ⟪fourierEmbedding m (testLp hu),fourierEmbedding m x⟫_ℝ = l2Inner u x := by
  rw [(fourierEmbedding m).inner_map_map,L2.inner_def,l2Inner]
  apply integral_congr_ae
  filter_upwards [testLp_ae hu] with t ht
  rw [ht,Real.inner_apply,mul_comm]

private theorem packet_pair {v : E m → ℝ} {w : Fin m → E m → ℝ}
    (hu : u ∈ testFunctions S) (hv : v ∈ testFunctions S)
    (hw : ∀ i, w i ∈ testFunctions S) (d : ℝ) (c : Fin m → ℝ)
    (h : ∀ t, packetFn u t = d * u t + v t + ∑ i, c i * w i t) (x : RealSpace m) :
    l2Inner (packetFn u) x = d * l2Inner u x + l2Inner v x +
      ∑ i, c i * l2Inner (w i) x := by
  have hi (i : Fin m) := (window_integrable (hw i) x).const_mul (c i)
  have huv : Integrable (fun t => d * (u t * x t) + v t * x t) :=
    ((window_integrable hu x).const_mul d).add (window_integrable hv x)
  unfold l2Inner
  simp_rw [h,add_mul,Finset.sum_mul,mul_assoc]
  rw [integral_add huv (integrable_finsetSum _ fun i _ => hi i),
    integral_add ((window_integrable hu x).const_mul d) (window_integrable hv x),
    integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

/-- Test the exterior equation against the two real components of a windowed
plane wave. No derivatives of the L² representatives are required. -/
theorem weak_plane {m : ℕ} {K : Set (E m)} {x y : RealSpace m} {a b : ℝ} {u : E m → ℝ}
    (hu : u ∈ testFunctions Kᶜ)
    (hx : exteriorTest K (fourierEmbedding m x)
      (a • fourierEmbedding m x + b • fourierEmbedding m y)) (ξ : E m) :
    (↑(kin ξ + a - 1) : ℂ) * windowFT u x ξ + (b : ℂ) * windowFT u y ξ =
      windowFT (lap u) x ξ - ∑ i : Fin m,
        (↑(2 * (2 * Real.pi * ξ i)) : ℂ) * Complex.I * windowFT (pd i u) x ξ := by
  have h {v : E m → ℝ} (hv : v ∈ testFunctions Kᶜ) :
      l2Inner (packetFn v) x = a * l2Inner v x + b * l2Inner v y := by
    have he := hx v hv
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      test_pair (packet_test hv),test_pair hv,test_pair hv] at he
    exact he
  have hc := h (cosWin_test hu ξ)
  have hs := h (sinWin_test hu ξ)
  rw [packet_pair (cosWin_test hu ξ) (cosWin_test (lap_test hu) ξ)
    (fun i => sinWin_test (partial_test hu i) ξ) (1-kin ξ) (fun i => 2 * (2 * π * ξ i))
    (packet_cosWin hu ξ)] at hc
  rw [packet_pair (sinWin_test hu ξ) (sinWin_test (lap_test hu) ξ)
    (fun i => cosWin_test (partial_test hu i) ξ) (1-kin ξ) (fun i => -(2 * (2 * π * ξ i)))
    (packet_sinWin hu ξ)] at hs
  have hp (i : Fin m) := window_parts (partial_test hu i) x ξ
  simp only [window_parts hu,window_parts (lap_test hu),hp]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.re_sum,
      Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,add_zero,zero_add,
      sub_zero,zero_sub,Finset.sum_neg_distrib,sub_neg_eq_add]
  · linarith only [hc]
  · simp only [neg_mul,Finset.sum_neg_distrib] at hs
    linarith only [hs]

private theorem window_grad_pair (hu : u ∈ testFunctions S) (ξ x : E m) :
    gradSq (cosWin ξ u) x + gradSq (sinWin ξ u) x =
      gradSq u x + kin ξ * u x ^ 2 := by
  rw [gradSq,gradSq,gradSq,← sum_freq_sq,Finset.sum_mul,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_cosWin hu,pd_sinWin hu]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cosWin,sinWin]
  linear_combination ((pd i u x)^2 + (2*π*ξ i)^2*(u x)^2) * sin_sq_add_cos_sq (angle ξ x)

/-- The two real tests for a windowed plane wave. Their mass and
energy add exactly at every frequency, including the origin. -/
theorem window_trials (hu : u ∈ testFunctions S) (ξ : E m) :
    ∃ a ∈ testFunctions S, ∃ b ∈ testFunctions S,
      mass a + mass b = mass u ∧ energy a + energy b = energy u + kin ξ * mass u ∧
      ∀ x : RealSpace m, (l2Inner a x)^2 + (l2Inner b x)^2 = ‖windowFT u x ξ‖^2 := by
  have hc := cosWin_test hu ξ
  have hs := sinWin_test hu ξ
  refine ⟨_,hc,_,hs,?_,?_,?_⟩
  · unfold mass
    rw [← integral_add (test_sq_integrable hc) (test_sq_integrable hs)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      unfold cosWin sinWin
      linear_combination (u t)^2 * sin_sq_add_cos_sq (angle ξ t)
  · have hi {v : E m → ℝ} (hv : v ∈ testFunctions S) : Integrable (gradSq v) :=
      integrable_finsetSum _ fun i _ => test_sq_integrable (partial_test hv i)
    unfold energy mass
    rw [← integral_add (hi hc) (hi hs),← integral_const_mul,
      ← integral_add (hi hu) ((test_sq_integrable hu).const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall (window_grad_pair hu ξ))
  intro x
  rw [window_parts hu,Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

end DrumProof.Grid.Frequency
