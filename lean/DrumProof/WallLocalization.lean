-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallCut
public import DrumProof.WallDiscard
public import DrumProof.OpeningBound
public import DrumProof.WallInterval
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Phase.Channel Module

variable {m : ℕ} [NeZero m] {D S K : Set (E m)}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    {hD : MeasurableSet D} {hS : MeasurableSet S} {hK : MeasurableSet K}
    {hKD : K ⊆ D} {hKS : K ⊆ S}
    {ν μ : Measure (E m)} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {t ζ γ b c a M h : ℝ} {i j : ℕ}
    {e : E m} {σ : Measure (E m)} [IsFiniteMeasure σ] {C R : ℝ} {θ : E m → ℝ}

open scoped ContDiff

/-- A physical bound on the compression over D outside the retained
core. The constant must be uniform in the choice of buffer width. -/
def DiscardBound (hD : MeasurableSet D) (hK : MeasurableSet K)
    (T : FourierSpace m →ₗ[ℝ] FourierSpace m) (t C : ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (N : sectionSpace (hD.diff hK) →ₗ[ℝ] F),
    LowBand.TraceBound ⊤ LinearMap.id N C ∧
    let J := sectionExtend hD (hD.diff hK) sdiff_subset
    ∀ v, ⟪(sectionMetric hD).cut T (J v),J v⟫_ℝ ≤ ‖N v‖^2 + t/16 * ‖v‖^2

theorem wall_localization
    (hw : WallComparison hD T σ t) (hdisc : DiscardBound hD hK T t c)
    (hcap : Cap T) (hlower : ∀ v, a * ⟪hemisphere m v,v⟫_ℝ ≤ ⟪T v,v⟫_ℝ)
    (ht : 0 < t) (he : ‖e‖ = 1) (houter : OuterBound e σ)
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hKD : K ⊆ D) (hKS : K ⊆ S)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (hR : 2 ≤ R)
    (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2) (hb : 16 ≤ b * ζ^2)
    (hθ : ContDiff ℝ ∞ θ) (htheta : ∀ x, 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖gradient θ x‖ ≤ C)
    (hz : ∀ x ∈ K, θ x = 0) (hs : tsupport (fun x => cos (θ x)) ⊆ D) :
    ∃ i j : ℕ, (i : ℝ) ≤ openingRate m R ζ * (vol (S \ K) + σ.real S) ∧
      (j : ℝ) * t ≤ 16*c ∧ Nonempty
        (Localization (coreMaps hD hS hK hKD hKS) T (core hS)
          (wallForm γ b (openingMeasure K S σ)) (wallControl b (openingMeasure K S σ))
          a t ζ γ (1+C^2) i j) := by
  obtain ⟨F,hF,hF',N,hN,htr⟩ := hdisc
  let p := sectionMetric hD
  have hp (w) : 0 ≤ ⟪p.cut T w,w⟫_ℝ := by rw [p.cut_pair]; exact hcap.positive _
  obtain ⟨j,hj,A,hA⟩ := wall_discard_conditions hD hS hK hKD hKS (p.cut T)
    (p.cut_symm hcap.symm) hp N ht hN htr
  obtain ⟨i,hi,Q,hQ⟩ := opening_bound he houter hS hf K hR hζ hc hb
  obtain ⟨B,hB⟩ := wall_cut_map hD hS hθ hs
  let ν := openingMeasure K S σ
  have hb' : 0 ≤ b := (pos_of_mul_pos_left (show 0 < b*ζ^2 by linarith) (sq_nonneg _)).le
  have h (v : sectionSpace hS) (hv : v ∈ core hS) (hq : Q v = 0) :
      ‖p.J (B v) - (sectionMetric hS).J v‖ ≤ ζ * wallControl b ν v ∧
      wallForm γ b ν v ≤ wallSquare hD T t (B v) +
        (γ + (1+C^2)*ζ^2)*wallControl b ν v^2 := by
    obtain ⟨u,hu,hu'⟩ := hv
    exact wall_compare hw hK hθ htheta hz hs hg hb' hζ.le hu hu' (hB v _ hu hu') (hQ v hq _ hu hu')
  refine ⟨i,j,hi,hj,⟨⟨hcap,hlower,?_,?_,Q,B,fun v hv hq => (h v hv hq).1,
    fun v hv hq => (h v hv hq).2,A,hA⟩⟩⟩
  · intro v hv
    exact (wall_profile hv hg' hb' ν).1.trans_eq
      (compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)).symm
  intro v hv hpos
  exact ((wall_profile hv hg' hb' ν).2.1 hpos).trans_eq
    (congrArg (3 * ·) (compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)).symm)

end DrumProof.Grid.Frequency
