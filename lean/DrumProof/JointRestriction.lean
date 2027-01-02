-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandMaps
public import DrumProof.JointBand
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter
open scoped ENNReal

variable {V Y H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : Measure V} [μ.IsAddHaarMeasure]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H →ₗ[ℝ] (V × ℝ) → ℂ}
    {θ : Y → V × ℝ → ℝ} {J j γ b M : ℝ}

def upperEnergy (μ : Measure V) (J : ℝ) (u : V × ℝ → ℂ) :=
  ∫ t, joint t * ‖u t‖^2 ∂upperMeasure μ J

def upperOutput (μ : Measure V) (c J : ℝ) (θ : Y → V × ℝ → ℝ) (u : V × ℝ → ℂ) :=
  evaluate (upperMeasure μ J) c θ u

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [μ.IsAddHaarMeasure] in
omit [BorelSpace V] in
theorem upper_mono (hj : j ≤ J) : upperMeasure μ j ≤ upperMeasure μ J :=
  Measure.prod_mono (Measure.restrict_mono (show upper j ⊆ upper (V := V) J from
    fun _ ht => ⟨ht.1,ht.2.trans hj⟩) (le_refl μ)) (le_refl (volume : Measure ℝ))

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [μ.IsAddHaarMeasure] in
theorem positive_joint (μ : Measure V) (J : ℝ) : ∀ᵐ t ∂upperMeasure μ J, 0 < joint t := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := μ) (upper_measurable J))] with t ht
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr ht.1)

theorem upper_maps (ν : Measure Y) [IsFiniteMeasure ν] (c : ℝ) (hj : 1 ≤ J)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, AEStronglyMeasurable (g v) (upperMeasure μ J))
    (hi : ∀ v, Integrable (fun t => joint t * ‖g v t‖^2) (upperMeasure μ J)) :
    ∃ (P : H →ₗ[ℝ] Lp ℂ 2 (upperMeasure μ J)) (R : H →ₗ[ℝ] Lp ℝ 2 ν),
      (∀ v, ‖P v‖^2 = upperEnergy μ J (g v)) ∧
      (∀ v, ⇑(R v) =ᵐ[ν] upperOutput μ c J θ (g v)) ∧
      TraceBound ⊤ P R (upperCost μ c J * ν.real univ) := by
  obtain ⟨hk,hv⟩ := upper_kernel μ hj
  obtain ⟨P,R,_,hP,hR,h⟩ := band_maps ν c (positive_joint μ J)
    (by unfold joint; fun_prop) hk ht hc hg hi
  unfold upperCost
  rw [← hv]
  exact ⟨P,R,hP,hR,h⟩

omit [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y] in
theorem output_sq {ν : Measure Y} {u : Lp ℝ 2 ν} {f : Y → ℝ}
    (h : ⇑u =ᵐ[ν] f) : ‖u‖^2 = ∫ y, f y ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  simp [hy,sq]

/-- The two upper-band restrictions on the original real trial space.
The measures ν and σ are respectively the penalty and potential measures.
The same proof works for a singular ν and for any intermediate cutoff j. -/
theorem joint_restriction {ν σ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (c : ℝ) (hj : 1 ≤ j) (hJ : j ≤ J)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, AEStronglyMeasurable (g v) (upperMeasure μ J))
    (hi : ∀ v, Integrable (fun t => joint t * ‖g v t‖^2) (upperMeasure μ J))
    (lo tail : H →ₗ[ℝ] Lp ℝ 2 σ) (orig : H → Y → ℝ) (excess base : H → ℝ)
    (hs : ∀ v, ∀ᵐ y ∂σ, lo v y + upperOutput μ c J θ (g v) y + tail v y = orig v y)
    (hγ : 0 < γ) (hb : 0 < b) (hm : 0 < M) (hcut : 3*M ≤ γ*(J^2-1))
    (hhigh : ∀ v, (J^2-1)*‖tail v‖^2 ≤ excess v) :
    ∃ m : ℕ, γ*m ≤ 2*b*(upperCost μ c j * ν.real univ) +
        6*M*(upperCost μ c J * σ.real univ) ∧
      ∃ D : H →ₗ[ℝ] (Fin m → ℝ), ∀ v, D v = 0 →
        base v - γ*(upperEnergy μ J (g v)+excess v) +
          b*(∫ y, upperOutput μ c j θ (g v) y ^ 2 ∂ν) - 3*M*‖lo v‖^2 ≤
        base v - M*(∫ y, orig v y ^ 2 ∂σ) := by
  have hle : upperMeasure μ j ≤ upperMeasure μ J := upper_mono hJ
  obtain ⟨P,out,hP,hout,h₁⟩ := upper_maps ν c hj ht hc
    (fun v => (hg v).mono_measure hle) (fun v => (hi v).mono_measure hle)
  obtain ⟨Q,mid,hQ,hmid,h₂⟩ := upper_maps σ c (hj.trans hJ) ht hc hg hi
  have hsub v : ‖P v‖^2 ≤ ‖Q v‖^2 := by
    rw [hP,hQ]
    exact integral_mono_measure hle ((positive_joint μ J).mono fun _ h =>
      mul_nonneg h.le (sq_nonneg _)) (hi v)
  obtain ⟨m,hm',D,hD⟩ := joint_conditions P Q out lo mid tail excess base hsub hγ hb hm
    (fun v => cutoff_suffices hγ.le hcut (hhigh v)) h₁ h₂
  refine ⟨m,hm',D,?_⟩
  intro v hv
  have he : ⇑(lo v + mid v + tail v) =ᵐ[σ] orig v := by
    filter_upwards [Lp.coeFn_add (lo v + mid v) (tail v),Lp.coeFn_add (lo v) (mid v),
      hmid v,hs v] with y hy hy' hy'' hz
    rw [hy,Pi.add_apply,hy',Pi.add_apply,hy'']
    exact hz
  have h := hD v hv
  rw [hQ,output_sq (hout v),output_sq he] at h
  exact h

end DrumProof.Grid.Frequency
