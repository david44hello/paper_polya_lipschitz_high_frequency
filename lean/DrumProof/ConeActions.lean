-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeEnvelope
public import DrumProof.ConeOperator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Cone
open scoped ComplexConjugate
variable {m : ℕ} {v y ξ : E m} {p q : E m → ℂ} {r a σ δ : ℝ}

open Local

theorem op_le {f g : E m → ℂ} (hf : Symbol f) (hg : Symbol g)
    (h : ∀ ξ, ‖f ξ‖ ≤ ‖g ξ‖) (u : RealSpace m) : ‖op f hf u‖ ≤ ‖op g hg u‖ := by
  rw [← (fourierEmbedding m).norm_map (op f hf u),← (fourierEmbedding m).norm_map (op g hg u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [op_ae hf u,op_ae hg u] with ξ hv hw
  rw [hv,hw,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

theorem op_form (hp : Symbol p) (hu : ∀ ξ, ‖p ξ‖ ≤ 1) (hz : ∀ ξ, kin ξ ≤ 1 → p ξ = 0)
    (g : RealSpace m) : ‖op p hp g‖^2 ≤ Local.upperEnergy g := by
  rw [← (fourierEmbedding m).norm_map (op p hp g),← norm_integral]
  have hi := (Lp.memLp (fourierEmbedding m g)).norm.integrable_sq
  have hj : Integrable (fun ξ => if 1 < kin ξ then ‖fourierEmbedding m g ξ‖^2 else 0) := by
    classical
    convert hi.indicator (show MeasurableSet {ξ : E m | 1 < kin ξ} from
      measurableSet_lt measurable_const (by unfold kin; fun_prop)) using 1
    funext ξ
    simp [indicator]
  apply integral_mono_ae (Lp.memLp _).norm.integrable_sq hj
  filter_upwards [op_ae hp g] with ξ he
  rw [he,norm_mul]
  split
  · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hu _)) _
  · rename_i h
    simp [hz ξ (le_of_not_gt h)]

theorem op_contract (hp : Symbol p) (hu : ∀ ξ, ‖p ξ‖ ≤ 1) (g : RealSpace m) :
    ‖op p hp g‖ ≤ ‖g‖ :=
  ((op p hp).le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg _) (op_bound hp hu))

theorem model_sub (h₁ : Symbol p) (h₂ : Symbol q) {f : E m → ℂ} (h₃ : Symbol f)
    (h : ∀ ξ, ‖p ξ - q ξ - f ξ‖ ≤ δ) (g : RealSpace m) :
    ‖op p h₁ g - op q h₂ g - op f h₃ g‖ ≤ δ*‖g‖ := by
  rw [← (fourierEmbedding m).norm_map (_ - _),map_sub,map_sub,
    ← (fourierEmbedding m).norm_map g]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let u := fourierEmbedding m (op p h₁ g)
  let v := fourierEmbedding m (op q h₂ g)
  let w := fourierEmbedding m (op f h₃ g)
  filter_upwards [Lp.coeFn_sub (u-v) w,Lp.coeFn_sub u v,op_ae h₁ g,op_ae h₂ g,op_ae h₃ g]
    with ξ he he' hp hq hf
  unfold u v w at *
  rw [he,Pi.sub_apply,he',Pi.sub_apply,hp,hq,hf,← sub_mul,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

theorem model_add (h₁ : Symbol p) (h₂ : Symbol q) {f : E m → ℂ} (h₃ : Symbol f)
    (h : ∀ ξ, ‖p ξ + q ξ - f ξ‖ ≤ δ) (g : RealSpace m) :
    ‖op p h₁ g + op q h₂ g - op f h₃ g‖ ≤ δ*‖g‖ := by
  rw [← (fourierEmbedding m).norm_map (_ - _),map_sub,map_add,
    ← (fourierEmbedding m).norm_map g]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let u := fourierEmbedding m (op p h₁ g)
  let v := fourierEmbedding m (op q h₂ g)
  let w := fourierEmbedding m (op f h₃ g)
  filter_upwards [Lp.coeFn_sub (u+v) w,Lp.coeFn_add u v,op_ae h₁ g,op_ae h₂ g,op_ae h₃ g]
    with ξ he he' hp hq hf
  unfold u v w at *
  rw [he,Pi.sub_apply,he',Pi.add_apply,hp,hq,hf,← add_mul,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

theorem low_eq (h : Symbol (lowBand (m := m))) (g : RealSpace m) :
    fourierEmbedding m (op _ h g) = root m (fourierEmbedding m g) := by
  apply Lp.ext
  filter_upwards [op_ae h g,root_ae (fourierEmbedding m g)] with ξ he hf
  rw [he,hf,Complex.real_smul]
  rfl

theorem low_bounded (ξ : E m) : ‖lowBand ξ‖ ≤ 1 := by
  rw [lowBand,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (symbol_bounds ξ).1]
  exact (symbol_bounds ξ).2

theorem low_zero (h : Symbol (lowBand (m := m))) (g : RealSpace m) :
    Low (op _ h g) := by
  filter_upwards [op_ae h g] with ξ he hξ
  simp [he,lowBand,symbol,f,max_eq_right (sub_nonpos.mpr hξ.le)]

theorem low_orth (h : Symbol (lowBand (m := m))) (hp : Symbol p)
    (hz : ∀ ξ, kin ξ ≤ 1 → p ξ = 0) (g : RealSpace m) :
    ⟪op _ h g,op _ hp g⟫_ℝ = 0 := by
  rw [← (fourierEmbedding m).inner_map_map,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [low_zero h g,op_ae hp g] with ξ he hf
  rcases le_or_gt (kin ξ) 1 with hξ|hξ
  · simp [hf,hz _ hξ]
  simp [he hξ]

end Cone

end DrumProof.Grid.Frequency
