-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialOverlap
public import DrumProof.StableConsequences
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.FreeStretch
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Grid.Frequency.BV
variable {d : ℕ} {U : Set (E d)} {e : E d}

theorem low_stretch (hd : 2 ≤ d) (hU : Drum U) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ e : E d, ‖e‖ = 1 → ∀ L : ℝ, 0 < L → ∀ k : ℝ, 0 < k → k ≤ k₀ →
        (count (stretch U e L) (k^2) : ℝ) ≤ ε * L * k^d := by
  intro ε hε
  have hp := overlapCost_pos d
  obtain ⟨T,hT,ht⟩ := overlap_far hU (show 0 < ε / (overlapCost d) by positivity)
  refine ⟨1/T,by positivity,?_⟩
  intro e he L hL k hk hK
  obtain ⟨f⟩ := Grid.Frame.exists_frame (by omega : 1 ≤ d) he
  let z : E (d-1) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖f.trans z‖ = 1 := by simp [z]
  have h := overlap_bound (by omega : 1 ≤ d) (stretched_drum hU he hL) hv hk hT ((le_div_iff₀ hT).mp hK)
  rw [overlap_stretch hU he hL (f.orthogonal _)] at h
  have hx := (le_div_iff₀ (by positivity)).mp (ht _ hv)
  linarith only [h,mul_le_mul_of_nonneg_left hx (show 0 ≤ L*k^d by positivity)]

theorem low_strict (hd : 2 ≤ d) (hU : Drum U) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ e : E d, ‖e‖ = 1 → ∀ L : ℝ, 0 < L → ∀ k : ℝ, 0 < k → k ≤ k₀ →
        0 < deficit (stretch U e L) k := by
  have hw := weyl_pos d
  have hv := hU.vol_pos
  obtain ⟨k₀,hk₀,h⟩ := low_stretch hd hU _ (half_pos (mul_pos hw hv))
  refine ⟨k₀,hk₀,?_⟩
  intro e he L hL k hk hK
  rw [deficit,stretched_volume U he hL]
  linarith only [h e he L hL k hk hK,show 0 < weyl d * vol U * L * k^d by positivity]

theorem stable_bounded (hd : 2 ≤ d) (hU : Drum U) {S : Set (E d)}
    (hS : IsCompact S) (he : ∀ e ∈ S, ‖e‖ = 1) (hs : StableFamily U S) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, M ≤ L → ∀ e ∈ S, ∀ k : ℝ, 0 < k → k ≤ K →
      0 < deficit (stretch U e L) k := by
  obtain ⟨ε,hε,low⟩ := low_strict hd hU
  by_contra! hn
  choose L hL a ha k hk hkK hbad using fun n : ℕ =>
    hn ((n:ℝ)+1) (by positivity)
  have hLp (n : ℕ) : 0 < L n := lt_of_lt_of_le (by positivity) (hL n)
  have hLt : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n => (le_add_of_nonneg_right zero_le_one).trans (hL n)) tendsto_natCast_atTop_atTop
  have hmem (n : ℕ) : (a n,k n) ∈ S ×ˢ Icc ε K := by
    refine ⟨ha n,le_of_not_gt fun h => ?_,hkK n⟩
    exact (low _ (he _ (ha n)) _ (hLp n) _ (hk n) h.le).not_ge (hbad n)
  obtain ⟨⟨e,r⟩,⟨hes,hr⟩,φ,hφ,hl⟩ := (hS.prod isCompact_Icc).tendsto_subseq hmem
  have hev := hs (a ∘ φ) (fun i => ha (φ i)) e hes (continuous_fst.continuousAt.tendsto.comp hl)
    (L ∘ φ) (k ∘ φ) (fun i => hLp (φ i)) (hLt.comp hφ.tendsto_atTop)
    r (hε.trans_le hr.1) (fun i => hk (φ i)) (continuous_snd.continuousAt.tendsto.comp hl)
  obtain ⟨i,hi⟩ := hev.exists
  exact hi.not_ge (hbad (φ i))

theorem stable_planar (hh : UniformAxes 2)
    (h : ∀ U : Set (E 2), Drum U → FinitePerimeter U → StableFamily U (Metric.sphere 0 1)) :
    AnisotropicPlane := by
  intro U hU hf
  obtain ⟨K,_,high⟩ := high_stretch (by decide) hh hU hf
  obtain ⟨M,hM,mid⟩ := stable_bounded (by decide) hU (isCompact_sphere (0:E 2) 1)
    (fun _ hx => by simpa using hx) (h U hU hf) K
  apply Planar.map_of_axial
  refine ⟨M,hM,?_⟩
  intro e he L hL k hk
  rcases le_total K k with ht|ht
  · exact high e he L (hM.trans_le hL) k ht
  · exact mid L hL e (by simpa using he) k hk ht

theorem stable_three
    (h : ∀ R : ℝ, 0 < R → ∀ U : Set (E 3), ∀ e : E 3, Stack U e R → StableFamily U {e}) :
    BoundedStretchThree := by
  intro R hR U e hU K _
  obtain ⟨M,hM,mid⟩ := stable_bounded (by decide) hU.1 isCompact_singleton
    (by simpa using hU.2.1) (h R hR U e hU) K
  exact ⟨M,hM,fun L hL => mid L hL e rfl⟩


end DrumProof.FreeStretch
