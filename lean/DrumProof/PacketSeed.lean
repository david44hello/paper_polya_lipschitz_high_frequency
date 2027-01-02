-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketLaplacian
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Mask
open scoped InnerProductSpace FourierTransform

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ} {q s C : ℝ}

def testLp (hu : u ∈ testFunctions S) : RealSpace m :=
  (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).toLp u

theorem testLp_ae (hu : u ∈ testFunctions S) : ⇑(testLp hu) =ᵐ[volume] u :=
  (hu.1.continuous.memLp_of_hasCompactSupport (p := 2) hu.2.1).coeFn_toLp

theorem testLp_support (hu : u ∈ testFunctions S) : Supported (testLp hu) S := by
  filter_upwards [testLp_ae hu] with x hx
  intro hn
  rw [hx]
  by_contra h
  exact hn (hu.2.2 (subset_tsupport u (Function.mem_support.mpr h)))

theorem testLp_spectral (hu : u ∈ testFunctions S) :
    ⇑(fourierEmbedding m (testLp hu)) =ᵐ[volume] 𝓕 (toC u) := by
  have hi := (hu.1.continuous.integrable_of_hasCompactSupport hu.2.1).congr (testLp_ae hu).symm
  exact (embedding_ae _ hi).trans (Eventually.of_forall fun ξ =>
    Real.fourier_congr_ae ((testLp_ae hu).fun_comp Complex.ofReal) ξ)

structure Seed (S : Set (E m)) (q s C : ℝ) where
  v : RealSpace m
  a : RealSpace m
  vs : Supported v S
  asupp : Supported a S
  unit : ‖v‖ = 1
  uniform : ∀ᵐ x, |v x| ≤ C
  spectral : ∀ᵐ ξ, fourierEmbedding m v ξ = (1-kin ξ) • fourierEmbedding m a ξ
  error : ‖q^2 • a - v‖ ≤ s

theorem normalize_pair {a v : RealSpace m} (hs : 0 < s)
    (hz : 0 < ‖a‖) (he : (1+s)*‖q^2 • a - v‖ ≤ s * q^2 * ‖a‖)
    (hq : 0 < q) (ha : Supported a S) (hv : Supported v S)
    (hm : ∀ᵐ ξ, fourierEmbedding m v ξ = (1-kin ξ) • fourierEmbedding m a ξ)
    (hc : ∀ᵐ x, |v x| ≤ C) : Nonempty (Seed S q s (C/‖v‖)) := by
  have ht := norm_sub_norm_le (q^2 • a) v
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  have hl : ‖q^2 • a - v‖ ≤ s*‖v‖ :=
    by linarith only [he,mul_le_mul_of_nonneg_left ht hs.le]
  have hp : 0 < ‖v‖ := by
    by_contra! hn
    linarith only [hl,ht,mul_nonpos_of_nonneg_of_nonpos hs.le hn,hn,mul_pos (sq_pos_of_pos hq) hz]
  let c := ‖v‖⁻¹
  have hcp : 0 < c := inv_pos.mpr hp
  have hsub {x : RealSpace m} (hx : Supported x S) : Supported (c • x) S := by
    filter_upwards [hx,Lp.coeFn_smul c x] with y h h'
    intro hy
    rw [h',Pi.smul_apply,h hy,smul_zero]
  refine ⟨⟨c • v,c • a,hsub hv,hsub ha,?_,?_,?_,?_⟩⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcp,inv_mul_cancel₀ hp.ne']
  · filter_upwards [hc,Lp.coeFn_smul c v] with x h h'
    rw [h',Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hcp,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h hcp.le
  · rw [map_smul,map_smul]
    filter_upwards [hm,Lp.coeFn_smul c (fourierEmbedding m v),
      Lp.coeFn_smul c (fourierEmbedding m a)] with ξ h h' h''
    rw [h',h'',Pi.smul_apply,Pi.smul_apply,h,smul_comm]
  rw [smul_comm (q^2),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hcp]
  exact (inv_mul_le_iff₀ hp).mpr (by linarith only [hl])

theorem seed_of_residual (hu : u ∈ testFunctions S) (hs : 0 < s) (hq : 0 < q)
    (hz : 0 < ‖testLp hu‖)
    (he : (1+s)*‖q^2 • testLp hu - testLp (packet_test hu)‖ ≤ s*q^2*‖testLp hu‖) :
    ∃ C : ℝ, Nonempty (Seed S q s C) := by
  obtain ⟨C,hC⟩ := (packet_test hu).2.1.exists_bound_of_continuous (packet_test hu).1.continuous
  refine ⟨_,normalize_pair hs hz he hq (testLp_support hu) (testLp_support (packet_test hu)) ?_
    (C := C) ?_⟩
  · filter_upwards [testLp_spectral hu,testLp_spectral (packet_test hu)] with ξ ha hv
    rw [ha,hv,packet_fourier hu]
  filter_upwards [testLp_ae (packet_test hu)] with x hx
  rw [hx,← Real.norm_eq_abs]
  exact hC x

end DrumProof.Grid.Frequency
