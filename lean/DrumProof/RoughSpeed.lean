-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughParameters
public import DrumProof.RoughCount
public import DrumProof.RoughCenters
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

def Sample (F : Set (E m)) (w H ρ p r : ℝ) : Prop :=
  volume F ≠ ⊤ ∧ ∃ K D : Set (E m), IsOpen K ∧ volume K ≠ ⊤ ∧
    volume (tube K 1) ≠ ⊤ ∧ IsOpen D ∧ volume D ≠ ⊤ ∧
    Good K D (max H (8*w)) (min ρ 1) ∧ vol (tube K 1) ≤ p ∧ vol (F ∆ K)+vol D ≤ r

theorem Good.windows (hw : 32 ≤ w) (h : Good K D (max H (8*w)) (min ρ 1)) :
    ∀ y, ball y (2*w) ⊆ D ∨ Plane K (4*w) 1 y := by
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  exact plane_center hm (by linarith) (by linarith : 2*w ≤ 4*w) zero_lt_one
    (h.mono (by rw [show 2*(4*w) = 8*w by ring]; exact le_max_right _ _) (min_le_right _ _))

def gainRate (m : ℕ) (ε g w : ℝ) := ε*g/4/(packVolume m*(20*w)^m)
def lossRate (m : ℕ) (ε w : ℝ) := 50*ε/(packVolume m*(w/16)^m)

theorem gain_pos (m : ℕ) (he : 0 < ε) (hg : 0 < γ) (hw : 0 < w) :
    0 < gainRate m ε γ w := by have := pack_pos m; unfold gainRate; positivity

theorem loss_pos (m : ℕ) (he : 0 < ε) (hw : 0 < w) :
    0 < lossRate m ε w := by have := pack_pos m; unfold lossRate; positivity

variable {n : ℕ} {y : Fin n → E m} {G F : Set (E m)} {p r : ℝ}

theorem Plan.interval (h : Plan b w ε γ τ c t H ρ U V η)
    (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (ho : IsOpen S) (hf : volume S ≠ ⊤) (hk : IsOpen K) (hks : K ⊆ S)
    (htube : volume (tube K 1) ≠ ⊤)
    (hd : IsOpen D) (hfd : volume D ≠ ⊤) (hgood : Good K D H ρ)
    {g : Finset (Fin n)} (hs : ∀ i ∈ g, ball (y i) 1 ⊆ K)
    (hin : ∀ i ∈ g, ball (y i) 1 ⊆ tube K (3*w))
    {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (J : ℝ) {l : ℝ} (hl : 0 < l) (A B : X →ₗ[ℝ] sectionSpace ho.measurableSet)
    (hx : ∀ v, A v ∈ core ho.measurableSet) (hy' : ∀ v, B v ∈ core ho.measurableSet) :
    let Z := S \ K
    LimitPassage (traceFamily (priceMap b y ε) ((sectionMetric ho.measurableSet).J.comp A))
      (traceFamily (priceMap b y ε) ((sectionMetric ho.measurableSet).J.comp B))
      (wallAction γ (1/4) (volume.restrict Z) J 3 0 l A B)
      (l * (π*weyl (m+1)*vol S - ε*b.gain/2*n + 50*ε*(n - g.card : ℝ) +
        errorCost m t γ (vol (tube K 1)) (vol Z) (U*(vol Z + vol D)) (V*(vol Z + vol D)))) := by
  intro Z
  let _ : IsFiniteMeasure (volume.restrict Z) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset sdiff_subset hf)
  have hraw := (h.raw ho hf hk hks hd hfd hgood).weaken (tube_measurable K (3*w))
    (by norm_num) h.positive.le (by linarith only [h.smallRaw] : t/6+γ ≤ t/3)
  have hgain := (h.gain ho hf hk hks hd hfd hgood).weaken (tube_measurable K (3*w))
    (by norm_num) h.positive.le (by linarith only [h.smallGain] : τ*ε/2+γ ≤ τ*ε)
  have hh := h.tune.interval hy ho hf hk hks htube le_rfl
    (show volume.restrict (S \ K) ≤ volume.restrict Z from le_rfl)
    (tube_measurable K (3*w)) hin (fun i hi => (hs i hi).trans hks) hraw (.inl hgain)
    J (by norm_num : (0:ℝ) ≤ 3) 0 hl A B hx hy'
  simpa only [Fintype.card_fin,show (0 : Measure (E m)).real univ = 0 by simp [Measure.real],
    mul_zero,add_zero] using hh

end Rough

end DrumProof.Grid.Frequency
