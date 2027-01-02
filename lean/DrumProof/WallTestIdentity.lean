-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallKinetic
public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace FourierTransform

set_option autoImplicit false

variable {m : ℕ} {D K : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}

/-- Polarize the smooth energy before passing to the form completion. -/
private theorem wall_kinetic_pair (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ)
    (T : WallTrace w) (x y : core hD) :
    (∫ ξ, kin ξ * ⟪fourierEmbedding m x.val.val ξ,fourierEmbedding m y.val.val ξ⟫_ℝ) =
      ⟪w.i x,w.i y⟫_ℝ - ⟪x.val,y.val⟫_ℝ - ⟪T.map (w.i x),T.map (w.i y)⟫_ℝ := by
  let q (z : core hD) (ξ : E m) := kin ξ * ‖𝓕 (toC z.val.val) ξ‖^2
  have he (z : core hD) := embedding_ae _ (section_integrable hD hf z.val)
  obtain ⟨hx,hx'⟩ := smooth_fourier_energy w T x
  obtain ⟨hy,hy'⟩ := smooth_fourier_energy w T y
  obtain ⟨hs,hs'⟩ := smooth_fourier_energy w T (x+y)
  have hp : (∫ ξ, q (x+y) ξ) - (∫ ξ, q x ξ) - (∫ ξ, q y ξ) =
      2 * (∫ ξ, kin ξ * ⟪fourierEmbedding m x.val.val ξ,fourierEmbedding m y.val.val ξ⟫_ℝ) := by
    dsimp only [q]
    rw [← integral_sub hs hx,← integral_sub (hs.sub' hx) hy,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he (x+y),he x,he y,
      Lp.coeFn_add (fourierEmbedding m x.val.val) (fourierEmbedding m y.val.val)]
      with ξ hxy h₁ h₂ ha
    rw [← hxy,← h₁,← h₂,Submodule.coe_add,Submodule.coe_add,map_add,ha,Pi.add_apply,
      norm_add_sq_real]
    ring
  dsimp only [q] at hp
  rw [hs',hx',hy'] at hp
  simp only [map_add,w.agree,Submodule.subtype_apply,norm_add_sq_real] at hp
  linarith only [hp]

private theorem packet_kinetic_pair {u : E m → ℝ} (hu : u ∈ testFunctions Kᶜ)
    (a b v : sectionSpace hD) (ha : a.val = testLp hu) (hb : b.val = testLp (packet_test hu)) :
    (∫ ξ, kin ξ * ⟪fourierEmbedding m a.val ξ,fourierEmbedding m v.val ξ⟫_ℝ) =
      ⟪a - b,v⟫_ℝ := by
  change _ = ⟪a.val - b.val,v.val⟫_ℝ
  rw [ha,hb,← (fourierEmbedding m).inner_map_map,map_sub,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (fourierEmbedding m (testLp hu))
    (fourierEmbedding m (testLp (packet_test hu))),testLp_spectral hu,
    testLp_spectral (packet_test hu)] with ξ hs hx hy
  rw [hs,Pi.sub_apply,hx,hy,packet_fourier hu,inner_sub_left,real_inner_smul_left]
  ring

/-- An exterior test has zero wall trace. Its shifted Laplacian therefore
recovers the test through the volume resolvent of the wall form. -/
theorem wall_test_identity [IsFiniteMeasure σ] (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ)
    (hi : Kᶜ ⊆ D) (hs : ∀ᵐ x ∂σ, x ∈ K) {u : E m → ℝ} (hu : u ∈ testFunctions Kᶜ) :
    ∃ a b : sectionSpace hD, a.val = testLp hu ∧ b.val = testLp (packet_test hu) ∧
      w.J (ContinuousLinearMap.adjoint w.J ((2:ℝ) • a - b)) = a := by
  have hd : u ∈ testFunctions D := ⟨hu.1,hu.2.1,hu.2.2.trans hi⟩
  obtain ⟨a,ha,ha'⟩ := section_test hD hd
  obtain ⟨b,_,hb'⟩ := section_test hD (packet_test hd)
  let x : core hD := ⟨a,ha⟩
  have ea : x.val.val = testLp hu := Lp.ext (ha'.symm.trans (testLp_ae hu).symm)
  have eb : b.val = testLp (packet_test hu) :=
    Lp.ext (hb'.symm.trans (testLp_ae (packet_test hu)).symm)
  refine ⟨x.val,b,ea,eb,?_⟩
  obtain ⟨T⟩ := wall_trace w hf
  have hz : T.map (w.i x) = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [T.square x hd ha']
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with t ht
    have h : u t = 0 := by
      by_contra hn
      exact hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn)) ht
    simp [h]
  suffices h : ContinuousLinearMap.adjoint w.J ((2:ℝ) • x.val - b) = w.i x by
    rw [h,w.agree]
    rfl
  apply ext_inner_right ℝ
  apply isClosed_property w.dense (isClosed_eq (by fun_prop) (by fun_prop))
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,w.agree,Submodule.subtype_apply,
    two_smul ℝ,inner_sub_left,inner_add_left]
  have hp := wall_kinetic_pair hf w T x y
  rw [packet_kinetic_pair hu x.val b y.val ea eb,hz,inner_zero_left,sub_zero,inner_sub_left] at hp
  linarith only [hp]

end DrumProof.Grid.Frequency
