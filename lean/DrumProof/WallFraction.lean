-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallBasis
public import DrumProof.WallTestIdentity
public import DrumProof.BasisCoupling
public import DrumProof.BasisWeights
public import DrumProof.FreeFraction
public import DrumProof.WindowIteration
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier ContinuousLinearMap
variable {m : ℕ} {D K T : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    {ι : Type} {δ ε : ℝ} {z : ℂ}

private theorem reality_sub {x y : FourierSpace m} (hx : Reality x) (hy : Reality y) :
    Reality (x-y) := by
  have he := Lp.coeFn_sub x y
  have ht : ∀ᵐ ξ, (x-y) (-ξ) = (⇑x-⇑y) (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae he
  filter_upwards [hx,hy,he,ht] with ξ h₁ h₂ ha hb
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,h₁,h₂,map_sub]

private theorem subtract_source (a d X Y x : sectionSpace hD)
    (U V : FourierSpace m) (p q c : ℝ)
    (he : ⟪d,X⟫_ℝ = ⟪a,p • X + q • Y - c • x⟫_ℝ)
    (hf : ⟪(sectionMetric hD).J d,U⟫_ℝ =
      ⟪(sectionMetric hD).J a,p • U + q • V - c • (sectionMetric hD).J x⟫_ℝ) :
    ⟪(sectionMetric hD).J d,(sectionMetric hD).J X-U⟫_ℝ =
      ⟪(sectionMetric hD).J a,p • ((sectionMetric hD).J X-U) +
        q • ((sectionMetric hD).J Y-V)⟫_ℝ := by
  have hJ (u v : sectionSpace hD) : ⟪(sectionMetric hD).J u,(sectionMetric hD).J v⟫_ℝ =
      ⟪u,v⟫_ℝ := (fourierEmbedding m).inner_map_map u.val v.val
  rw [inner_sub_right,hJ,he,hf]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,hJ]
  rw [real_inner_smul_right a X p,real_inner_smul_right a Y q,real_inner_smul_right a x c]
  ring

private theorem spectrum_test (w : WallSpectrum hD σ) {a d v : sectionSpace hD} {r : ℝ}
    (hr : (1+r) • w.J (adjoint w.J v) = v)
    (ht : w.J (adjoint w.J ((2:ℝ) • a - d)) = a) :
    ⟪v,d⟫_ℝ = (1-r)*⟪v,a⟫_ℝ := by
  have he : (1+r)*⟪v,a⟫_ℝ = ⟪v,(2:ℝ) • a - d⟫_ℝ := by
    conv_lhs => rw [← ht,← adjoint_inner_left,adjoint_inner_right,← real_inner_smul_left,hr]
  rw [inner_sub_right,real_inner_smul_right v a (2:ℝ)] at he
  linarith only [he]

variable [IsFiniteMeasure σ]

/-- The free equation and the penalized equation have identical sources
on the open complement of K. Subtracting gives homogeneous solutions. -/
theorem wall_fraction (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ)
    (hi : Kᶜ ⊆ D) (hs : ∀ᵐ x ∂σ, x ∈ K)
    (b : HilbertBasis ι ℝ (sectionSpace hD)) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, (1+r i) • w.J (adjoint w.J (b i)) = b i)
    (hz : GoodPole δ z) (c : ℂ) (hT : MeasurableSet T) {k : ℕ}
    (hε : 0 ≤ ε) (hF : FarRestriction K hT z k ε) :
    ∃ (P : sectionSpace hD →ₗ[ℝ] sectionSpace hD) (Q : FourierSpace m →ₗ[ℝ] FourierSpace m),
      (∀ i x, ⟪b i,P x⟫_ℝ = (c / ((r i:ℂ)-z)).re * ⟪b i,x⟫_ℝ) ∧
      (∀ x, ∀ᵐ ξ, Q x ξ = (c / ((kin ξ:ℂ)-z)).re • x ξ) ∧
      AfterConditions (k:ℝ) fun x =>
        ‖residual hT ((sectionMetric hD).J (P x) - Q ((sectionMetric hD).J x))‖ ≤
          ε * (4 * (‖c‖/δ) * ‖x‖) := by
  obtain ⟨P,hP,hP'⟩ := basis_fraction b hr hz c (F := Complex.reCLM) Complex.abs_re_le_norm
  obtain ⟨S,hS,hS'⟩ := basis_fraction b hr hz c (F := Complex.imCLM) Complex.abs_im_le_norm
  obtain ⟨Q,hQ⟩ := fraction_map (m := m) hz c (F := Complex.reCLM) Complex.abs_re_le_norm
  obtain ⟨U,hU⟩ := fraction_map (m := m) hz c (F := Complex.imCLM) Complex.abs_im_le_norm
  obtain ⟨A,hA⟩ := hF
  let J := (sectionMetric hD).J
  let X := J.comp P - Q.comp J
  let Y := J.comp S - U.comp J
  refine ⟨P,Q,hP,fun x => (hQ x).1,k,le_rfl,A.comp (X.prod Y),?_⟩
  intro x hx
  have hj (v : sectionSpace hD) : Reality (J v) :=
    real_transform v.val (section_integrable hD hf v)
  obtain ⟨hq,hq',hqr⟩ := hQ (J x)
  obtain ⟨hu,hu',hur⟩ := hU (J x)
  have hw : Helmholtz K z (X x) (Y x) := by
    refine ⟨reality_sub (hj _) (hqr (hj x)),reality_sub (hj _) (hur (hj x)),?_⟩
    have hb (u : E m → ℝ) (h : u ∈ testFunctions Kᶜ) :
        ⟪fourierEmbedding m (testLp (packet_test h)),X x⟫_ℝ =
          ⟪fourierEmbedding m (testLp h),(1-z.re) • X x + z.im • Y x⟫_ℝ ∧
        ⟪fourierEmbedding m (testLp (packet_test h)),Y x⟫_ℝ =
          ⟪fourierEmbedding m (testLp h),(1-z.re) • Y x + (-z.im) • X x⟫_ℝ := by
      obtain ⟨a,d,ha,hd,ht⟩ := wall_test_identity hf w hi hs h
      obtain ⟨h₁,h₂⟩ := basis_coupling b hr hz c x (P x) (S x) a d
        (fun i => hP i x) (fun i => hS i x) (fun i => spectrum_test w (he i) ht)
      obtain ⟨h₃,h₄⟩ := free_fraction_eq hz c (J x) hq hu h
      rw [← ha,← hd] at h₃ h₄ ⊢
      exact ⟨subtract_source a d _ _ x _ _ _ _ _ h₁ h₃,subtract_source a d _ _ x _ _ _ _ _ h₂ h₄⟩
    exact ⟨fun u h => (hb u h).1,fun u h => (hb u h).2⟩
  refine (hA _ _ hw hx).trans (mul_le_mul_of_nonneg_left ?_ hε)
  change ‖J (P x)-Q (J x)‖ + ‖J (S x)-U (J x)‖ ≤ _
  have hn (v) : ‖J v‖ = ‖v‖ := (sectionMetric hD).norm_ext v
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  rw [hn,hn]
  rw [hn] at hq' hu'
  linarith only [hP' x,hS' x,hq',hu']

end DrumProof.Grid.Frequency
