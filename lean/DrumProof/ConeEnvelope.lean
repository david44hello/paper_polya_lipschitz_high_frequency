-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeTarget
import Mathlib.Analysis.Real.Pi.Bounds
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

theorem Symbol.of_decay (h : Continuous p) (ht : Decays p) (hr : ∀ ξ, p (-ξ) = conj (p ξ)) :
    Local.Symbol p := by
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp
    (show ∀ᶠ ξ in cocompact (E m), ‖p ξ‖ < 1 from (show Tendsto p _ _ from ht).norm.eventually
      (gt_mem_nhds (by simp)))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h.continuousOn
  refine ⟨h,⟨max 1 C,?_⟩,hr⟩
  intro ξ
  by_cases hξ : ξ ∈ K
  · exact (hC ξ hξ).trans (le_max_right _ _)
  exact (hout hξ).le.trans (le_max_left _ _)

theorem envelope {ι : Type} (b : ι → Target m δ) (s : Finset ι) :
    ∃ N : E m → ℝ, Continuous N ∧ Tendsto N (cocompact (E m)) (𝓝 0) ∧
      (∀ ξ, N (-ξ) = N ξ) ∧ (∀ ξ, 0 ≤ N ξ) ∧ (∀ ξ, N ξ ≤ 1) ∧
      (∀ ξ, kin ξ ≤ 1 → N ξ = 0) ∧ ∀ i ∈ s, ∀ ξ, ‖(b i).h ξ‖ ≤ N ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,tendsto_const_nhds,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N,hn,ht,he,hp,hb,hz,hd⟩ := ih
    refine ⟨fun ξ => max (N ξ) ‖(b i).h ξ‖,hn.max (b i).symbol_h.continuous.norm,
      ?_,?_,fun ξ => (hp ξ).trans (le_max_left _ _),
      fun ξ => max_le (hb ξ) ((b i).norm_h ξ),?_,?_⟩
    · simpa using ht.max (show Tendsto (b i).h (cocompact (E m)) (𝓝 0) from (b i).decay_h).norm
    · intro ξ
      simp only [he,(b i).symbol_h.real,RCLike.norm_conj]
    · intro ξ hξ
      simp only [hz ξ hξ,(b i).zero_h ξ hξ,norm_zero,max_self]
    intro j hj ξ
    rcases Finset.mem_insert.mp hj with rfl|hh
    · exact le_max_right _ _
    exact (hd j hh ξ).trans (le_max_left _ _)

theorem low_symbol (m : ℕ) : Local.Symbol (lowBand (m := m)) ∧ Decays (lowBand (m := m)) := by
  have hc : Continuous (lowBand (m := m)) := by unfold lowBand symbol f kin; fun_prop
  have hr (ξ : E m) : lowBand (-ξ) = conj (lowBand ξ) := by simp [lowBand,symbol,kin]
  have ht : Decays (lowBand (m := m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall (0:E m) 1).compl_mem_cocompact] with ξ hξ
    have hh := not_le.mp (mt mem_closedBall.mpr hξ)
    rw [dist_zero_right] at hh
    have hl : 1 ≤ kin ξ := by
      unfold kin
      apply one_le_pow₀
      exact one_le_mul_of_one_le_of_one_le (by linarith only [Real.pi_gt_three]) hh.le
    simp [lowBand,symbol,f,max_eq_right (sub_nonpos.mpr hl)]
  exact ⟨Symbol.of_decay hc ht hr,ht⟩

end Cone

end DrumProof.Grid.Frequency
