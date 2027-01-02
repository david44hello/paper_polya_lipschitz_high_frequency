-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaps
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open Set Filter
open scoped Topology

variable {d : ℕ} {U : Set (E d)}

/-- Eventual strictness along converging directions and frequencies with positive
limiting frequency, as the stretch tends to infinity. -/
def StableFamily (U : Set (E d)) (S : Set (E d)) : Prop :=
  ∀ a : ℕ → E d, (∀ i, a i ∈ S) → ∀ e ∈ S, Tendsto a atTop (𝓝 e) →
  ∀ L k : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
  ∀ r : ℝ, 0 < r → (∀ i, 0 < k i) → Tendsto k atTop (𝓝 r) →
    ∀ᶠ i in atTop, 0 < deficit (stretch U (a i) (L i)) (k i)

/-- The low-frequency estimate keeps counterexamples away from zero, so directions
and frequencies have a common convergent subsequence with positive limiting frequency. -/
theorem stable_bounded (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U) {S : Set (E d)}
    (hS : IsCompact S) (he : ∀ e ∈ S, ‖e‖ = 1) (hs : StableFamily U S) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, M ≤ L → ∀ e ∈ S, ∀ k : ℝ, 0 < k → k ≤ K →
      0 < deficit (stretch U e L) k := by
  obtain ⟨ε,hε,low⟩ := low_strict hd hb hU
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

theorem stable_planar (hb : BandInput 2) (hh : UniformAxes 2)
    (h : ∀ U : Set (E 2), Drum U → FinitePerimeter U → StableFamily U (Metric.sphere 0 1)) :
    AnisotropicPlane := by
  intro U hU hf
  obtain ⟨K,_,high⟩ := high_stretch (by decide) hh hU hf
  obtain ⟨M,hM,mid⟩ := stable_bounded (by decide) hb hU (isCompact_sphere (0:E 2) 1)
    (fun _ hx => by simpa using hx) (h U hU hf) K
  apply Planar.map_of_axial
  refine ⟨M,hM,?_⟩
  intro e he L hL k hk
  rcases le_total K k with ht|ht
  · exact high e he L (hM.trans_le hL) k ht
  · exact mid L hL e (by simpa using he) k hk ht

theorem stable_three (hb : BandInput 3)
    (h : ∀ R : ℝ, 0 < R → ∀ U : Set (E 3), ∀ e : E 3, Stack U e R → StableFamily U {e}) :
    BoundedStretchThree := by
  intro R hR U e hU K _
  obtain ⟨M,hM,mid⟩ := stable_bounded (by decide) hb hU.1 isCompact_singleton
    (by simpa using hU.2.1) (h R hR U e hU) K
  exact ⟨M,hM,fun L hL => mid L hL e rfl⟩

end DrumProof
