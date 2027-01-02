-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalPolynomial
public import DrumProof.LocalWeighted
public import DrumProof.LocalMean
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}

variable {δ : ℝ} {ι : Type}

def Signal (u g : RealSpace m) : Prop :=
  ∀ᵐ ξ, fourierEmbedding m g ξ = √(weight (kin ξ)) • fourierEmbedding m u ξ

def Quiet (S : Set (E m)) (L ρ : ℝ) (v : E m) (u : RealSpace m) : Prop :=
  ∀ᵐ y, (∀ z ∈ S, dist z y < L → ⟪z-y,v⟫_ℝ ≤ ρ) → u y = 0

def upperEnergy (g : RealSpace m) :=
  ∫ ξ, if 1 < kin ξ then ‖fourierEmbedding m g ξ‖^2 else 0

/-- The same band operators for all directions. Each direction has a
pair of one-sided tests, with a common signed upper-band term. -/
structure Tests (m : ℕ) (δ : ℝ) (ι : Type) where
  A : Operator m
  N : Operator m
  H : ι → Operator m
  B : ι → Operator m
  C : ι → Operator m
  L : ℝ
  ρ : ℝ
  size : 0 < L
  margin : 0 < ρ
  small : ρ ≤ 1
  ca : Controlled A
  cn : Controlled N
  cb (i) : Controlled (B i)
  cc (i) : Controlled (C i)
  root_eq (g) : fourierEmbedding m (A g) = root m (fourierEmbedding m g)
  na (g) : ‖A g‖ ≤ ‖g‖
  nn (g) : ‖N g‖ ≤ ‖g‖
  high (g) : ‖N g‖^2 ≤ upperEnergy g
  low (g) : Low (A g)
  ortho (i g) : ⟪A g,H i g⟫_ℝ = 0
  bound (i g) : ‖H i g‖ ≤ ‖N g‖
  first (i g) : ‖(A g - H i g) - B i g‖ ≤ δ*‖g‖
  second (i g) : ‖(A g + H i g) - C i g‖ ≤ δ*‖g‖
  sides (v : E m) : ‖v‖ = 1 → ∃ i : ι, ∀ {S : Set (E m)} (hS : MeasurableSet S),
    volume S ≠ ⊤ → ∀ u ∈ core hS, ∀ g, Signal u.val g →
      Quiet S L ρ v (B i g) ∧ Quiet S L ρ (-v) (C i g)

def Supply (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, Nonempty (Tests m δ (Fin n))

theorem Tests.signal {hS : MeasurableSet S} (d : Tests m δ ι)
    (hf : volume S ≠ ⊤) {u : sectionSpace hS} (hu : u ∈ core hS) :
    ∃ g : RealSpace m, Signal u.val g ∧ ‖g‖^2 = wallControl (1/4) 0 u^2 ∧
      ‖d.N g‖^2 ≤ multiplier Frequency.high u.val ∧
      ∀ {D : Set (E m)} (hD : MeasurableSet D),
        Boundary.output hD ((sectionMetric hS).J u) = mask hD (d.A g) := by
  obtain ⟨g,hg,hG,he⟩ := Local.signal hS hf hu
  refine ⟨g,hg,hG,(d.high g).trans_eq he,?_⟩
  intro D hD
  have hA : hemisphere m ((sectionMetric hS).J u) = fourierEmbedding m (d.A g) :=
    ((d.root_eq g).trans (signal_root (v := u) hg)).symm
  rw [Boundary.output,hA]
  congr 1
  apply ext_inner_right ℝ
  intro v
  exact (ContinuousLinearMap.adjoint_inner_left
    (fourierEmbedding m).toContinuousLinearMap v (fourierEmbedding m (d.A g))).trans
      ((fourierEmbedding m).inner_map_map _ _)

theorem quiet_mask {u : RealSpace m} {L : ℝ}
    (h : Quiet S L ρ v u) (hD : MeasurableSet D)
    (he : ∀ y ∈ D, ∀ z ∈ S, dist z y < L → ⟪z-y,v⟫_ℝ ≤ ρ)
    (x : E m) (R : ℝ) : mask hD (cut x R u) = 0 := by
  apply Lp.ext
  filter_upwards [h,mask_ae hD (cut x R u),
    mask_ae (show MeasurableSet (ball x R) from measurableSet_ball) u,
    Lp.coeFn_zero ℝ 2 (volume : Measure (E m))] with y hy hd hb hz
  rw [hz,Pi.zero_apply,hd]
  by_cases h₀ : y ∈ D
  · rw [indicator_of_mem h₀,cut,hb]
    by_cases h₁ : y ∈ ball x R
    · rw [indicator_of_mem h₁,hy (he y h₀)]
    exact indicator_of_notMem h₁ _
  exact indicator_of_notMem h₀ _

end Local

end DrumProof.Grid.Frequency
