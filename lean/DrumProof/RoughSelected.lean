-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCharge
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

open Phase.Channel
open scoped symmDiff
variable [NeZero m] {b : Bump m} {ε τ η U V C : ℝ}
variable {F E₀ : Set (E m)} {p₀ r₀ : ℝ} {q : E m}

def Price (m : ℕ) [NeZero m] (t γ U V η C : ℝ) :=
  ∀ p v a : ℝ, 0 ≤ p → 0 ≤ v → 0 ≤ a →
    errorCost m t γ p v (U*(v+a)) (V*(v+a)) + debitRate (m+1) γ (1/4)*v ≤
      η*p+C*(v+a)

/-- A single list for all heights in an interval. The actual trial
may be on any open subset G of the current slice F. -/
theorem Plan.selected (h : Plan b w ε γ τ c t H ρ U V η) (hη : 0 < η)
    (hC : 0 < C) (hprice : Price m t γ U V η C)
    (h₀ : Sample E₀ w H ρ p₀ r₀) (hq : ‖q‖ ≤ w) :
    let a := gainRate m ε b.gain w
    let d := lossRate m ε w
    ∃ (n : ℕ) (y : Fin n → E m), (Pairwise fun i j => 2 ≤ dist (y i) (y j)) ∧
      ∀ {F G : Set (E m)} {p r : ℝ}, Sample F w H ρ p r → IsOpen G → G ⊆ F →
      ∃ (S : Set (E m)) (hS : MeasurableSet S), volume S ≠ ⊤ ∧ G ⊆ S ∧
      ∃ K : Set (E m), S \ K ⊆ G ∧
      ∀ {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
        (J : ℝ) {l : ℝ}, 0 < l →
      ∀ A B : X →ₗ[ℝ] sectionSpace hS, (∀ v, A v ∈ core hS) → (∀ v, B v ∈ core hS) →
      LimitPassage (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp A))
        (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp B))
        (wallAction γ (1/4) (volume.restrict (S \ K)) J 3 0 l A B)
        (l * (base m d C η (vol F) p r + d*vol (F ∆ E₀) -
          credit a d (change E₀ q) r₀ - ε*b.gain/4*n - debitRate (m+1) γ (1/4)*vol (S \ K))) := by
  intro a d
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨he₀,K₀,D₀,ho₀,hk₀,ht₀,_,hd₀,hp₀,_,hr₀⟩ := h₀
  obtain ⟨n,y,hy,hin,hout,hsize⟩ :=
    centers hm h.width ho₀ hk₀ ht₀ hd₀ he₀ (hp₀.windows h.width) hq
  have hsep : Pairwise fun i j => 2 ≤ dist (y i) (y j) := fun i j hij =>
    (show 2 ≤ 2*w by linarith only [h.width]).trans (hy hij)
  refine ⟨n,y,hsep,?_⟩
  rintro F G p r ⟨hf,K,D,ho,hk,htube,hd,hfd,hgood,hp,hr⟩ hg hgf
  obtain ⟨g,hg₁,hg₂,hbad⟩ :=
    count_bad hm h.width ho hk hk₀ hfd (hgood.windows h.width) hy hin hout
  have hs := ho.union hg
  have hsf := measure_union_ne_top hk (measure_ne_top_of_subset hgf hf)
  refine ⟨K ∪ G,hs.measurableSet,hsf,subset_union_right,K,by tauto_set,?_⟩
  intro X _ _ _ J l hl A B hx hy'
  have hh := h.interval hsep hs hsf ho subset_union_left htube hd hfd
    (hgood.mono (le_max_left _ _) (min_le_left _ _)) hg₁ hg₂ J hl A B hx hy'
  exact hh.mono (mul_le_mul_of_nonneg_left (charges (b := b) hη hC h.tune.eps
    (by linarith only [h.width] : 0 < w) hf hk hgf he₀ hr hr₀ hp hsize hbad
    (hprice _ _ _ (vol_nonneg _) (vol_nonneg _) (vol_nonneg _))) hl.le)

end Rough

end DrumProof.Grid.Frequency
