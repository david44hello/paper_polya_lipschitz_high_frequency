-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter
open scoped InnerProductSpace

variable {Ξ Y H : Type} [MeasurableSpace Ξ] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y]
    {κ : Measure Ξ} {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H →ₗ[ℝ] Ξ → ℂ} {s : Ξ → ℝ} {θ : Y → Ξ → ℝ}

def realize {X : Type} [AddCommGroup X] [Module ℝ X] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (u : X →ₗ[ℝ] Ξ → K) (hu : ∀ v, MemLp (u v) 2 κ) :
    X →ₗ[ℝ] Lp K 2 κ where
  toFun v := (hu v).toLp _
  map_add' v w := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
    rw [map_add]
  map_smul' c v := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
    rw [map_smul]
    rfl

theorem realized_norm {X : Type} [AddCommGroup X] [Module ℝ X] {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (u : X →ₗ[ℝ] Ξ → K) (hu : ∀ v, MemLp (u v) 2 κ) (v : X) :
    ‖realize u hu v‖^2 = ∫ t, ‖u v t‖^2 ∂κ := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have he : ⇑(realize u hu v) =ᵐ[κ] u v := (hu v).coeFn_toLp
  filter_upwards [he] with t ht
  rw [ht,real_inner_self_eq_norm_sq]

def rows (k : Y → Ξ → ℂ) (hk : ∀ y, MemLp (k y) 2 κ) (hg : ∀ v, MemLp (g v) 2 κ) :
    H →ₗ[ℝ] Y → ℝ where
  toFun v y := row κ (k y) (g v)
  map_add' v w := by
    funext y
    have h (x) : Integrable (fun t => k y t * g x t) κ := (hk y).integrable_mul (hg x)
    simp only [row,map_add,Pi.add_apply,mul_add,integral_add (h v) (h w),Complex.add_re]
  map_smul' a v := by
    funext y
    simp only [row,map_smul,Pi.smul_apply,mul_smul_comm,integral_smul,Complex.smul_re,
      RingHom.id_apply]

theorem rows_mem (c : ℝ) {d : Ξ → ℝ} (hd : 0 ≤ᵐ[κ] d) (hi : Integrable d κ)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, MemLp (g v) 2 κ) (v : H) :
    MemLp (rows _ (wave_mem c hd hi ht) hg v) 2 ν := by
  have hm := row_continuous c hd hi ht hc (hg v)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_const (c^2 * (∫ t, d t ∂κ) * (∫ t, ‖g v t‖^2 ∂κ))).mono_nonneg
  · exact (hm.pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => sq_nonneg _
  refine Eventually.of_forall fun y => (row_bound (wave_mem c hd hi ht y) (hg v)).trans_eq ?_
  rw [integral_congr_ae (wave_sq c hd θ y),integral_const_mul]

/-- Construct the two maps on the original trial space. Their values are
the exact weighted Fourier amplitudes and real inverse Fourier restrictions. -/
theorem band_maps (ν : Measure Y) [IsFiniteMeasure ν] (c : ℝ)
    (hs : ∀ᵐ t ∂κ, 0 < s t) (hs' : Measurable s)
    (hi : Integrable (fun t => (s t)⁻¹) κ)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, AEStronglyMeasurable (g v) κ)
    (hi' : ∀ v, Integrable (fun t => s t * ‖g v t‖^2) κ) :
    ∃ (P : H →ₗ[ℝ] Lp ℂ 2 κ) (R : H →ₗ[ℝ] Lp ℝ 2 ν),
      (∀ v, ⇑(P v) =ᵐ[κ] weighted s g v) ∧
      (∀ v, ‖P v‖^2 = ∫ t, s t * ‖g v t‖^2 ∂κ) ∧
      (∀ v, ⇑(R v) =ᵐ[ν] evaluate κ c θ (g v)) ∧
      TraceBound ⊤ P R (c^2 * (∫ t, (s t)⁻¹ ∂κ) * ν.real univ) := by
  have eq (v : H) : (fun t => ‖weighted s g v t‖^2) =ᵐ[κ] fun t => s t * ‖g v t‖^2 := by
    filter_upwards [hs] with t h
    change ‖(↑(√(s t)) : ℂ) * g v t‖^2 = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt h.le]
  have hw (v : H) : MemLp (weighted s g v) 2 κ := by
    have hm : AEStronglyMeasurable (weighted s g v) κ :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp hs')).aestronglyMeasurable.mul (hg v)
    exact (memLp_two_iff_integrable_sq_norm hm).mpr ((hi' v).congr (eq v).symm)
  have hd : 0 ≤ᵐ[κ] (fun t => (s t)⁻¹) := hs.mono fun _ ht => inv_nonneg.mpr ht.le
  let P := realize _ hw
  let U := rows _ (wave_mem c hd hi ht) hw
  have hU : ∀ v, MemLp (U v) 2 ν := rows_mem c hd hi ht hc hw
  let R := realize U hU
  have hP v : ‖P v‖^2 = ∫ t, s t * ‖g v t‖^2 ∂κ :=
    (realized_norm _ hw v).trans (integral_congr_ae (eq v))
  have hu v : U v = evaluate κ c θ (g v) := funext (cancel_weight c hs θ v)
  refine ⟨P,R,fun v => (hw v).coeFn_toLp,hP,fun v =>
    (hU v).coeFn_toLp.trans (EventuallyEq.of_eq (hu v)),?_⟩
  refine restriction_trace c hs hs' hi ht hc (fun v _ => hg v) (fun v _ => hi' v)
    (fun v _ => (hP v).ge) ?_
  intro v _
  rw [show R = realize U hU from rfl,realized_norm,hu v]
  simp only [Real.norm_eq_abs,sq_abs]

end DrumProof.Grid.Frequency
