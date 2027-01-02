-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughPlane
public import DrumProof.RoughBump
public import DrumProof.RoughTrace
public import DrumProof.RoughExcess
public import DrumProof.RoughSmooth
public import DrumProof.RoughCompare
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

variable [NeZero m]

/-- Smooth the part of the input on K. After discarding finitely many
directions on the excess, the upper energy and low output are stable.
The threshold and the smoothing scale are chosen before the sections. -/
theorem approx (m : ℕ) [NeZero m] (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S K : Set (E m)} (hS : MeasurableSet S), volume S ≠ ⊤ →
      MeasurableSet K →
      ∃ (n : ℕ) (D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ C*vol (S \ K) ∧
      ∀ v ∈ core hS, D v = 0 →
      ∀ (g : RealSpace m), Signal v.val g →
      let W := wallControl (1/4) (volume.restrict (S \ K)) v
      ‖g‖ ≤ W → ∀ (A : Operator m), (∀ u, fourierEmbedding m (A u) = root m (fourierEmbedding m u)) →
        ∃ (T : Set (E m)) (ht : MeasurableSet T), volume T ≠ ⊤ ∧
          (∀ x ∈ T, ∃ z ∈ K, dist x z < 2*s) ∧
          ∃ u ∈ core ht, ∃ g' : RealSpace m, Signal u.val g' ∧
          ‖g'‖ ≤ (1+s)*W ∧ ‖A g - A g'‖ ≤ 2*s*W ∧
          Local.upperEnergy g' ≤ Local.upperEnergy g + (2*s+s^2)*W^2 := by
  obtain ⟨k,hk,hc,hr,hp,hn,hi⟩ := bump m hs
  have hi' : Integrable (toC k) :=
    Complex.ofRealCLM.integrable_comp (hk.continuous.integrable_of_hasCompactSupport hc)
  have hp' : Continuous (𝓕 (toC k)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (E m))
      Real.continuous_fourierChar continuous_inner hi'
  obtain ⟨C,hC,hcond⟩ := conditions m
  obtain ⟨B,hB,htrace⟩ := trace hi (show 0 < s/6 by positivity)
  refine ⟨C+B,by positivity,?_⟩
  intro S K hS hf hK
  have hZ := hS.diff hK
  have hz := measure_ne_top_of_subset (show S \ K ⊆ S from sdiff_subset) hf
  obtain ⟨n,D,hd,hD⟩ := hcond hS hf hZ hz
  obtain ⟨l,L,hl,hL⟩ := htrace hZ hz
  obtain ⟨M,hM⟩ := combine D (L.comp (pickup hS hZ))
  refine ⟨n+l,M,by push_cast; rw [add_mul]; exact add_le_add hd hl,?_⟩
  intro v hv hzero g hg W hw A ha
  obtain ⟨hd',hl'⟩ := hM v hzero
  obtain ⟨T,ht,hf',hnear,u,hu,he⟩ := smooth hk hc hs hr hS hf hK hv
  obtain ⟨g',hg',_,_⟩ := Local.signal ht hf' hu
  refine ⟨T,ht,hf',hnear,u,hu,g',hg',compare hs hp' hp hn g g' W hw ?_ A ha⟩
  intro y hy
  have hq := mul_le_mul_of_nonneg_left (hD v hv hd') (show 0 ≤ s/6 by positivity)
  refine (hL _ hl' y ?_).trans (hq.trans_eq ?_)
  · rw [pickup_eq hS hK,map_sub]
    filter_upwards [hy,hg,hg',he,Lp.coeFn_sub (fourierEmbedding m v.val)
      (fourierEmbedding m (mask hK v.val))] with ξ h hg₁ hg₂ hu₁ hx
    rw [h,hg₁,hg₂,hu₁,hx,Pi.sub_apply,Complex.real_smul,Complex.real_smul]
    ring
  · change s/6 * (6*W) = s*W
    ring

end Rough

end DrumProof.Grid.Frequency
