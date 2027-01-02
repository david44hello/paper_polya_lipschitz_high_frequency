-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSpectrum
public import DrumProof.SmoothCore
public import DrumProof.CoreIndex
public import DrumProof.Directional
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module Barrier Phase
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    {r : ℝ} {n : ℕ}

/-- Dimension bound for smooth trial spaces with the given penalty.
Both the volume and the singular integral use the actual smooth function. -/
def WallRankLE (D : Set (E m)) (σ : Measure (E m)) (r : ℝ) (n : ℕ) : Prop :=
  ∀ V : Submodule ℝ (E m → ℝ), FiniteDimensional ℝ V → V ≤ testFunctions D →
    (∀ u ∈ V, u ≠ 0 → energy u + (∫ y, u y^2 ∂σ) < r * DrumProof.mass u) →
    finrank ℝ V ≤ n

private theorem wall_smooth_iff (hf : volume D ≠ ⊤) (x : core hD) :
    let u := (smoothCore hD hf x).val
    energy u + (∫ y, u y^2 ∂σ) < r * DrumProof.mass u ↔
      wallNorm σ x < (1+r) * ‖x.val‖^2 := by
  intro u
  rw [wallNorm_eq σ x (smoothCore hD hf x).property (smoothCore_rep hD hf x)]
  dsimp only [u]
  rw [smoothCore_mass]
  constructor <;> intro h <;> linarith

private theorem rank_of_pullback {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (hn : WallRankLE D σ r n) (P : Y ≃ₗ[ℝ] testFunctions D) (A B : Y → ℝ)
    (he : ∀ x, A x < B x →
      energy (P x).val + (∫ y, (P x).val y^2 ∂σ) < r * DrumProof.mass (P x).val)
    (U : Submodule ℝ Y) (hU : FiniteDimensional ℝ U)
    (hu : ∀ x ∈ U, x ≠ 0 → A x < B x) : finrank ℝ U ≤ n := by
  let f := (testFunctions D).subtype.comp (P.toLinearMap.comp U.subtype)
  have hi : Function.Injective f := Subtype.val_injective.comp
    (P.injective.comp Subtype.val_injective)
  rw [← LinearMap.finrank_range_of_inj hi]
  apply hn (LinearMap.range f) inferInstance (by
    rintro _ ⟨x,rfl⟩
    exact (P x.val).property)
  rintro _ ⟨x,rfl⟩ hx
  have hx' : x.val ≠ 0 := by
    intro hz
    exact hx (by rw [show x = 0 from Subtype.ext hz,map_zero])
  exact he x.val (hu _ x.property hx')

private theorem transfer_rank {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : X → ℝ} {j : X →ₗ[ℝ] H} (w : CoreSpectrum j A) (P : X ≃ₗ[ℝ] testFunctions D)
    (hq : QuadraticOn A) (hp : ∀ x, x ≠ 0 → 0 < A x)
    (heq : ∀ x, energy (P x).val + (∫ y, (P x).val y ^ 2 ∂σ) < r*DrumProof.mass (P x).val ↔
      A x < (1+r)*‖j x‖^2) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (w.modes.below r).card ≤ n ↔ WallRankLE D σ r n := by
  constructor
  · intro hn V hV hv he
    let g : V →ₗ[ℝ] testFunctions D := Submodule.inclusion hv
    let f := P.symm.toLinearMap.comp g
    have hi : Function.Injective f := P.symm.injective.comp (Submodule.inclusion_injective hv)
    rw [← LinearMap.finrank_range_of_inj hi]
    apply le_trans _ hn
    apply w.core_rank_le hr'
    rintro _ ⟨v,rfl⟩ hx
    have hv' : v.val ≠ 0 := by
      intro hz
      exact hx (by rw [show v = 0 from Subtype.ext hz,map_zero])
    apply (heq (f v)).mp
    have h : P (f v) = g v := P.apply_symm_apply _
    rw [h]
    exact he v.val v.property hv'
  intro hn
  apply w.count_le_of_core_rank hq hp (by linarith : 0 < 1+r)
  exact rank_of_pullback hn P A (fun x => (1+r)*‖j x‖^2) (fun x => (heq x).mpr)

theorem wall_rank_iff [IsFiniteMeasure σ] (hf : volume D ≠ ⊤)
    (w : WallSpectrum hD σ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (w.modes.below r).card ≤ n ↔ WallRankLE D σ r n := by
  have hq : QuadraticOn (fun x : core hD => wallNorm σ x) :=
    ((QuadraticOn.sq_norm (core hD).subtype).mul 2).sub (barrier_quad hD hf σ)
  have hp (x : core hD) (hx : x ≠ 0) : 0 < wallNorm σ x := by
    have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx')).trans_le (wallNorm_lower σ x)
  exact transfer_rank w (smoothCore hD hf) hq hp (wall_smooth_iff hf) hr hr'

/-- The free realization retains every strict smooth trial space. -/
theorem free_count_of_trial (hf : volume D ≠ ⊤) (w : WallSpectrum hD 0)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : Trial D r n) :
    n ≤ (w.modes.below r).card := by
  obtain ⟨V,hV,hv,hn,he⟩ := h
  rw [← hn]
  have hcap := (wall_rank_iff hf w hr hr').mp le_rfl
  exact hcap V hV hv (by simpa using he)

/-- Every nonempty open drum in positive dimension has dilates with
arbitrarily many low modes. This tests the normalization at energy one. -/
theorem large_dilate_modes (hm : 1 ≤ m) (h : Drum D) (k : ℕ) :
    ∃ (s : ℝ) (_ : 0 < s) (hs : Drum (dilateSet s D))
      (w : WallSpectrum hs.1.measurableSet 0), k+1 ≤ (w.modes.below 1).card := by
  let s := 1 + eigenvalue D k
  have hp := eigenvalue_nonneg D k
  have hs : 0 < s := by unfold s; linarith
  have hd := h.dilate hs
  obtain ⟨w⟩ := wall_spectrum hd.1.measurableSet hd.2.2 0
  refine ⟨s,hs,hd,w,free_count_of_trial hd.2.2 w zero_le_one le_rfl
    (trial_of_eigenvalue hm hd ?_)⟩
  rw [eigenvalue_dilateSet hs, zpow_neg, zpow_ofNat, inv_mul_lt_iff₀ (by positivity)]
  unfold s
  nlinarith [sq_nonneg (eigenvalue D k)]

end DrumProof.Grid.Frequency
