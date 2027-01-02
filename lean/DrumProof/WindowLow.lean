-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Metric LowBand Filter
open scoped ENNReal InnerProductSpace FourierTransform

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)}

private theorem window_section (hS : MeasurableSet S) {u : E m → ℝ}
    (hu : u ∈ testFunctions S) (hb : ∀ t, |u t| ≤ 1) :
    ∃ W : RealSpace m →ₗ[ℝ] sectionSpace hS, ∀ x : RealSpace m,
      (⇑(W x).val =ᵐ[volume] fun t => u t * x t) ∧ ‖W x‖ ≤ ‖mask hS x‖ := by
  have hzero (t : E m) (ht : t ∉ S) : u t = 0 := by
    by_contra hn
    exact ht (hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn)))
  have hle (x : RealSpace m) (t : E m) : ‖u t * x t‖ ≤ ‖x t‖ := by
    rw [norm_mul,Real.norm_eq_abs (u t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb t)
  have hm (x : RealSpace m) : MemLp (fun t => u t * x t) 2 :=
    (Lp.memLp x).mono (hu.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall (hle x))
  let T : RealSpace m →ₗ[ℝ] RealSpace m :=
    { toFun := fun x => (hm x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add x y] with t ht
        rw [ht,Pi.add_apply,Pi.add_apply,mul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        rw [RingHom.id_apply]
        grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul c x] with t ht
        rw [ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  have hae (x) : ⇑(T x) =ᵐ[volume] fun t => u t * x t := (hm x).coeFn_toLp
  have hs (x) : T x ∈ sectionSpace hS := by
    apply (section_iff hS _).mpr
    filter_upwards [hae x] with t ht
    intro hn
    rw [ht,hzero t hn,zero_mul]
  refine ⟨T.codRestrict (sectionSpace hS) hs, fun x => ⟨hae x,?_⟩⟩
  change ‖T x‖ ≤ ‖mask hS x‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hae x,mask_ae hS x] with t ht ht'
  rw [ht,ht']
  by_cases h : t ∈ S
  · rw [indicator_of_mem h]
    exact hle x t
  rw [indicator_of_notMem h,hzero t h,zero_mul]

private theorem window_bessel (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {n : ℕ} (v : Fin n → sectionSpace hS) (hs : Short LinearMap.id v) (ξ : E m) :
    ∑ i, ‖𝓕 (toC (v i).val) ξ‖^2 ≤ vol S := by
  have h (F : ℂ →L[ℝ] ℝ) :
      ∑ i, (F (𝓕 (toC (v i).val) ξ))^2 ≤ ‖component hS hf ξ F‖^2 := by
    refine le_trans (le_of_eq ?_) (bessel v (component hS hf ξ F) hs)
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.id_apply,real_inner_comm,component_pair]
  have hh := add_le_add (h Complex.reCLM) (h Complex.imCLM)
  rw [← Finset.sum_add_distrib,components_total] at hh
  simpa only [Complex.sq_norm,Complex.normSq_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    ← sq] using hh

private theorem window_restriction (R : ℝ) (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    ∃ T : sectionSpace hS →ₗ[ℝ] Lp ℂ 2 (volume.restrict (ball (0 : E m) R)),
      (∀ v, ‖T v‖^2 = ∫ ξ in ball (0 : E m) R, ‖𝓕 (toC v.val) ξ‖^2) ∧
      TraceBound ⊤ LinearMap.id T (vol (ball (0 : E m) R) * vol S) := by
  let F : sectionSpace hS →ₗ[ℝ] E m → ℂ :=
    { toFun := fun v => 𝓕 (toC v.val)
      map_add' := by
        intro v w
        funext ξ
        have h (L : ℂ →L[ℝ] ℝ) :
            L (𝓕 (toC (v+w).val) ξ) = L (𝓕 (toC v.val) ξ + 𝓕 (toC w.val) ξ) := by
          rw [map_add,← component_pair hS hf,← component_pair hS hf,← component_pair hS hf,
            inner_add_left]
        exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)
      map_smul' := by
        intro c v
        funext ξ
        have h (L : ℂ →L[ℝ] ℝ) :
            L (𝓕 (toC (c • v).val) ξ) = L (c • 𝓕 (toC v.val) ξ) := by
          rw [map_smul,← component_pair hS hf,← component_pair hS hf]
          exact real_inner_smul_left v (component hS hf ξ L) c
        exact Complex.ext (h Complex.reCLM) (h Complex.imCLM) }
  have hm (v : sectionSpace hS) : MemLp (F v) 2 (volume.restrict (ball (0 : E m) R)) := by
    have h : MemLp (𝓕 (toC v.val)) 2 :=
      MemLp.ae_eq (embedding_ae v.val (section_integrable hS hf v)) (Lp.memLp _)
    exact h.restrict _
  refine ⟨realize F hm,realized_norm F hm,?_⟩
  intro n v _ hs
  simp_rw [realized_norm]
  have hi (i) := (hm (v i)).norm.integrable_sq
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hc : IntegrableOn (fun _ => vol S) (ball (0 : E m) R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine (integral_mono (integrable_finsetSum _ fun i _ => hi i) hc
    (window_bessel hS hf v hs)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  rfl

/-- Finitely many real conditions control the Fourier mass of a windowed
physical vector in a ball, relative to its mass on the section. -/
theorem window_low {m : ℕ} (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set (E m)} (hS : MeasurableSet S), volume S ≠ ⊤ →
      ∀ u : E m → ℝ, u ∈ testFunctions S → (∀ x, |u x| ≤ 1) →
      ∃ k : ℕ, k ≤ C * vol S ∧ ∃ A : FourierSpace m →ₗ[ℝ] (Fin k → ℝ),
        ∀ x : RealSpace m, A (fourierEmbedding m x) = 0 →
          (∫ ξ in Metric.ball (0 : E m) R, ‖𝓕 (toC (fun t => u t * x t)) ξ‖^2) ≤
            (ε * ‖mask hS x‖)^2 := by
  refine ⟨vol (ball (0 : E m) R) / ε^2,div_nonneg (vol_nonneg _) (sq_nonneg _),?_⟩
  intro S hS hf u hu hb
  obtain ⟨W,hW⟩ := window_section hS hu hb
  obtain ⟨T,hT,ht⟩ := window_restriction R hS hf
  obtain ⟨k,hk,D,hD⟩ := ht.conditions he
  let p := compress (LinearIsometry.id : RealSpace m →ₗᵢ[ℝ] RealSpace m)
  refine ⟨k,?_,D.comp (W.comp p.Q),?_⟩
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hk
  intro x hx
  change D (W (p.Q (p.J x))) = 0 at hx
  rw [p.left] at hx
  have ha : toC (W x).val =ᵐ[volume] toC (fun t => u t * x t) :=
    (hW x).1.fun_comp Complex.ofReal
  have h := hT (W x)
  simp_rw [Real.fourier_congr_ae ha] at h
  rw [← h]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hD (W x) Submodule.mem_top hx).trans
    (mul_le_mul_of_nonneg_left (hW x).2 he.le)) 2

end DrumProof.Grid.Frequency
