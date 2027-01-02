-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeActions
public import DrumProof.ConeReflect
public import DrumProof.ConeFinite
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

theorem ListTargets.supply [NeZero m] (h : ListTargets m) : Supply m := by
  intro δ hd
  obtain ⟨n,b,L,ρ,hL,hρ,hu,hb⟩ := h δ hd
  obtain ⟨N,hc,ht,he,hp,h₁,hz,hhi⟩ := envelope b Finset.univ
  let F := fun ξ => (N ξ : ℂ)
  have hF : Decays F := by
    unfold Decays
    simpa [F,Function.comp_def] using ((Complex.continuous_ofReal.tendsto 0).comp ht)
  have hN : Symbol F := Symbol.of_decay (Complex.continuous_ofReal.comp hc) hF
    (fun ξ => by simp [F,he])
  have hbound (ξ) : ‖F ξ‖ ≤ 1 := by simpa [F,abs_of_nonneg (hp ξ)] using h₁ ξ
  have hzero (ξ) (hξ : kin ξ ≤ 1) : F ξ = 0 := by simp [F,hz ξ hξ]
  obtain ⟨hlow,hdec⟩ := low_symbol m
  refine ⟨n,⟨⟨op _ hlow,op _ hN,fun i => op _ (b i).symbol_h,
    fun i => op _ (b i).symbol_p,fun i => op _ (b i).reverse_symbol,L,ρ,hL,hρ,hu,
    symbol_controlled hlow hdec,symbol_controlled hN hF,
    fun i => symbol_controlled (b i).symbol_p (b i).decay_p,
    fun i => symbol_controlled (b i).reverse_symbol (b i).reverse_decay,
    low_eq hlow,op_contract hlow low_bounded,op_contract hN hbound,
    op_form hN hbound hzero,low_zero hlow,fun i => low_orth hlow (b i).symbol_h (b i).zero_h,
    ?_,fun i => model_sub _ _ _ (b i).near,fun i => model_add _ _ _ (b i).reverse_near,
    ?_⟩⟩⟩
  · intro i
    apply op_le
    intro ξ
    simpa [F,abs_of_nonneg (hp ξ)] using hhi i (Finset.mem_univ _) ξ
  intro v hv
  obtain ⟨i,hi⟩ := hb v hv
  refine ⟨i,?_⟩
  intro S hS hf u hu g hg
  exact ⟨test_support (b i).integrable _ (b i).formula hi hS hf hu hg,
    Target.reverse_quiet hi hS hf hu hg⟩

end Cone

end DrumProof.Grid.Frequency
