-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TubeExterior
public import DrumProof.PacketSeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace FourierTransform ComplexConjugate ENNReal
open Filter

variable {m : ℕ} {K : Set (E m)} {δ : ℝ} {c z : ℂ}

def Reality (x : FourierSpace m) : Prop :=
  ∀ᵐ ξ, x (-ξ) = conj (x ξ)

theorem real_transform (v : RealSpace m) (hi : Integrable v) :
    Reality (fourierEmbedding m v) := by
  have he := embedding_ae v hi
  have ht : ∀ᵐ ξ, fourierEmbedding m v (-ξ) = 𝓕 (toC v) (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae he
  filter_upwards [he,ht] with ξ hx hy
  rw [hx,hy,Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [toC,inner_neg_right,smul_eq_mul,← Complex.exp_conj,map_ofNat]

def polePart (c z : ℂ) (F : ℂ →L[ℝ] ℝ) (x : FourierSpace m) (ξ : E m) :=
  F (c * pole z (kin ξ)) • x ξ

def GoodPole (δ : ℝ) (z : ℂ) := 0 < δ ∧ δ ≤ 1 ∧ ‖z‖ ≤ 2 ∧
  ∀ r : ℝ, 0 ≤ r → δ ≤ ‖(r:ℂ)-z‖

variable {F : ℂ →L[ℝ] ℝ} {x : FourierSpace m}

theorem part_bound (h : GoodPole δ z) (c : ℂ) (hF : ∀ w, |F w| ≤ ‖w‖)
    (x : FourierSpace m) (ξ : E m) :
    ‖polePart c z F x ξ‖^2 ≤ (‖c‖*(4/δ))^2 * (capped (kin ξ)*‖x ξ‖^2) := by
  have hr : 0 ≤ kin ξ := sq_nonneg _
  have hp := pole_bound hr h.1 h.2.1 h.2.2.1 (h.2.2.2 _ hr)
  rw [polePart,norm_smul,Real.norm_eq_abs,mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he := hF (c * pole z (kin ξ))
  rw [norm_mul] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) (he.trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) 2
  rwa [← mul_assoc,mul_pow (‖c‖*(4/δ)),sq_sqrt (capped_nonneg _)] at hh

theorem part_map (h : GoodPole δ z) (c : ℂ) (hF : ∀ w, |F w| ≤ ‖w‖) :
    ∃ P : FourierSpace m →ₗ[ℝ] FourierSpace m, ∀ x,
      (⇑(P x) =ᵐ[volume] polePart c z F x) ∧
      ‖P x‖ ≤ ‖c‖*(4/δ)*√(cap x) ∧ (Reality x → Reality (P x)) := by
  have hm : Measurable (fun ξ : E m => F (c * pole z (kin ξ))) := by
    unfold pole kin
    fun_prop
  have hi (u : FourierSpace m) : MemLp (polePart c z F u) 2 := by
    have ha : AEStronglyMeasurable (polePart c z F u) volume :=
      hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
    rw [memLp_two_iff_integrable_sq_norm ha]
    exact ((cap_integrable u).const_mul ((‖c‖*(4/δ))^2)).mono_nonneg (ha.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (part_bound h c hF u))
  let P : FourierSpace m →ₗ[ℝ] FourierSpace m :=
    { toFun := fun u => (hi u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add u v] with ξ he
        rw [polePart,he,Pi.add_apply,Pi.add_apply,smul_add]
        rfl
      map_smul' := by
        intro a u
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul a u] with ξ he
        rw [polePart,he,Pi.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_comm]
        rfl }
  refine ⟨P,?_⟩
  intro u
  have he : ⇑(P u) =ᵐ[volume] polePart c z F u := (hi u).coeFn_toLp
  refine ⟨he,?_,?_⟩
  · have hd := h.1
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (cap_nonneg _),← norm_integral,cap,← integral_const_mul]
    apply integral_mono_ae (Lp.memLp _).norm.integrable_sq
      ((cap_integrable u).const_mul _)
    filter_upwards [he] with ξ hξ
    rw [hξ]
    exact part_bound h c hF u ξ
  intro hu
  have ht : ∀ᵐ ξ, P u (-ξ) = polePart c z F u (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae he
  filter_upwards [ht,he,hu] with ξ h₁ h₂ h₃
  rw [h₁,h₂,polePart,polePart,h₃,show kin (-ξ) = kin ξ by simp [kin]]
  simp [Complex.real_smul]

end DrumProof.Grid.Frequency
