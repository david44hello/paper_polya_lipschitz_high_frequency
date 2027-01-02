-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalBand
public import DrumProof.AmbientExtension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Barrier
open scoped InnerProductSpace FourierTransform

abbrev FourierSpace (m : ℕ) := Lp ℂ 2 (volume : Measure (E m))

variable {m : ℕ}

/-- Use the real Hilbert structure of the complex Fourier space. The zero
extension to physical space will be followed by this isometry. -/
def fourierEmbedding (m : ℕ) : RealSpace m →ₗᵢ[ℝ] FourierSpace m where
  toFun u := 𝓕 (Complex.ofRealCLM.compLp u)
  map_add' u v := by
    rw [show Complex.ofRealCLM.compLp (u+v) =
        Complex.ofRealCLM.compLp u + Complex.ofRealCLM.compLp v from
        (Complex.ofRealCLM.compLpₗ 2 volume).map_add u v]
    exact (Lp.fourierTransformₗᵢ (E m) ℂ).map_add _ _
  map_smul' c u := by
    rw [show Complex.ofRealCLM.compLp (c • u) = c • Complex.ofRealCLM.compLp u from
        (Complex.ofRealCLM.compLpₗ 2 volume).map_smul c u]
    exact ((Lp.fourierTransformₗᵢ (E m) ℂ).restrictScalars ℝ).map_smul _ _
  norm_map' u := by
    change ‖(𝓕 (Complex.ofRealCLM.compLp u) : FourierSpace m)‖ = ‖u‖
    rw [Lp.norm_fourier_eq]
    exact ContinuousLinearMap.norm_compLp_of_isometry (L := Complex.ofRealCLM)
      Complex.isometry_ofReal u

theorem embedding_ae (u : RealSpace m) (hu : Integrable u) :
    ⇑(fourierEmbedding m u) =ᵐ[volume] 𝓕 (toC u) := by
  have h₁ : Integrable (toC u) := Complex.ofRealCLM.integrable_comp hu
  have h₂ : MemLp (toC u) 2 := Complex.ofRealCLM.comp_memLp u
  have he : Complex.ofRealCLM.compLp u = h₂.toLp _ :=
    Lp.ext ((Complex.ofRealCLM.coeFn_compLp' u).trans h₂.coeFn_toLp.symm)
  change ⇑(𝓕 (Complex.ofRealCLM.compLp u) : FourierSpace m) =ᵐ[volume] _
  rw [he]
  exact toLp_fourier_ae_core h₁ h₂

def symbol (ξ : E m) := √(f (kin ξ))

theorem symbol_sq (ξ : E m) : symbol ξ ^ 2 = f (kin ξ) :=
  sq_sqrt (sqrt_nonneg _)

theorem symbol_bounds (ξ : E m) : 0 ≤ symbol ξ ∧ symbol ξ ≤ 1 := by
  refine ⟨sqrt_nonneg _,?_⟩
  unfold symbol f kin
  simp
  positivity

theorem symbol_mem (u : FourierSpace m) :
    MemLp (fun ξ => symbol ξ • u ξ) 2 := by
  have hm : Measurable (symbol (m := m)) := by unfold symbol f kin; fun_prop
  apply (Lp.memLp u).mono (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun ξ => by
    change ‖symbol ξ • u ξ‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (symbol_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bounds _).2

def root (m : ℕ) : FourierSpace m →ₗ[ℝ] FourierSpace m where
  toFun u := (symbol_mem u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(symbol_mem (u+v)).coeFn_toLp,Lp.coeFn_add u v,
      Lp.coeFn_add ((symbol_mem u).toLp _) ((symbol_mem v).toLp _),
      (symbol_mem u).coeFn_toLp,(symbol_mem v).coeFn_toLp] with ξ h h' h₁ h₂ h₃
    rw [h,h₁,Pi.add_apply,h₂,h₃,h',Pi.add_apply,smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(symbol_mem (c • u)).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((symbol_mem u).toLp _),(symbol_mem u).coeFn_toLp] with ξ h h' h₁ h₂
    rw [RingHom.id_apply,h,h₁,Pi.smul_apply,h₂,h',Pi.smul_apply,smul_comm]

theorem root_ae (u : FourierSpace m) :
    ⇑(root m u) =ᵐ[volume] fun ξ => symbol ξ • u ξ := (symbol_mem u).coeFn_toLp

theorem root_symm (m : ℕ) : (root m).IsSymmetric := by
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [root_ae u,root_ae v] with ξ hu hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

theorem root_bound (u : FourierSpace m) : ‖root m u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [root_ae u] with ξ h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (symbol_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bounds _).2

theorem root_form (u : FourierSpace m) :
    ‖root m u‖^2 = ∫ ξ, f (kin ξ) * ‖u ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [root_ae u] with ξ h
  rw [real_inner_self_eq_norm_sq,h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,symbol_sq]

theorem root_embedding (u : RealSpace m) (hu : Integrable u) :
    ‖root m (fourierEmbedding m u)‖^2 = multiplier f u := by
  rw [root_form]
  let F := fun ξ : E m => f (kin ξ) * ‖𝓕 (toC u) ξ‖^2
  have he : (fun ξ => f (‖ξ‖^2) * ‖amplitude u ξ‖^2) =
      fun ξ => ((2*π)^m)⁻¹ * F ((2*π)⁻¹ • ξ) := by
    funext ξ
    unfold F
    rw [amplitude_norm,kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm]
  unfold multiplier
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity),
    smul_eq_mul,← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards [embedding_ae u hu] with ξ h
  rw [h]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem adjoint_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : Y →ₗᵢ[ℝ] H) (x : H) :
    ‖J.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  let Q := J.toContinuousLinearMap.adjoint
  have ha : ⟪Q x,Q x⟫_ℝ = ⟪x,J (Q x)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap (Q x) x
  have hb := real_inner_le_norm x (J (Q x))
  rw [← ha,J.norm_map,real_inner_self_eq_norm_sq,sq] at hb
  rcases (norm_nonneg (Q x)).eq_or_lt with he|hp
  · exact he.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right hb hp

/-- The ambient metric is the same on every section, regardless of its
zero-extension isometry J. The restriction is the real Hilbert adjoint. -/
def compress (J : Y →ₗᵢ[ℝ] RealSpace m) : Compression Y (FourierSpace m) where
  R := root m
  J := ((fourierEmbedding m).comp J).toLinearMap
  Q := ((fourierEmbedding m).comp J).toContinuousLinearMap.adjoint.toLinearMap
  symm := root_symm m
  contract := root_bound
  adj x y := ContinuousLinearMap.adjoint_inner_left
    ((fourierEmbedding m).comp J).toContinuousLinearMap y x
  restriction := adjoint_bound _
  left x := by
    let L := (fourierEmbedding m).comp J
    apply ext_inner_right ℝ
    intro y
    exact (ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap y (L x)).trans
      (L.inner_map_map x y)

theorem compress_form (J : Y →ₗᵢ[ℝ] RealSpace m) (v : Y) (hv : Integrable (J v)) :
    ⟪(compress J).cut (compress J).free v,v⟫_ℝ = multiplier f (J v) := by
  rw [Compression.cut_pair]
  change ⟪root m (root m (fourierEmbedding m (J v))), fourierEmbedding m (J v)⟫_ℝ = _
  rw [root_symm m _ _,real_inner_self_eq_norm_sq,root_embedding _ hv]

/-- The actual free compression and lower-band restriction for the potential
cost of a section. The output measure need not be absolutely continuous. -/
theorem compressed_potential [NeZero m] {S : Set (E m)} (hS : volume S ≠ ⊤)
    (J : Y →ₗᵢ[ℝ] RealSpace m) (hJ : ∀ v, ∀ᵐ x, x ∉ S → J v x = 0)
    (ν : Measure (E m)) [IsFiniteMeasure ν] :
    ∃ (P : Y →ₗ[ℝ] LowSpace m) (R : Y →ₗ[ℝ] Lp ℝ 2 ν),
      (∀ v, ‖P v‖^2 = ⟪(compress J).cut (compress J).free v,v⟫_ℝ) ∧
      (∀ v, ⇑(R v) =ᵐ[ν] low (J v)) ∧
      LowBand.TraceBound ⊤ P R (lowCost m * ν.real univ) := by
  obtain ⟨P,R,hp,hr,h⟩ := potential_maps hS J.toLinearMap hJ ν
  exact ⟨P,R,fun v => (hp v).trans
    (compress_form J v (supported_integrable hS _ (hJ v))).symm,hr,h⟩

end DrumProof.Grid.Frequency
