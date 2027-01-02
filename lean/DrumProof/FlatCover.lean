-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatInterior
public import DrumProof.FlatStrip
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}

open LongSlab

theorem strip_cover (hm : 1 ≤ m) : Covered (m := m) Strip 0 := by
  intro H ρ κ hH hρ hk
  obtain ⟨η,he,he',ht,_⟩ := small_angle hH hρ zero_lt_one
  obtain ⟨r₀,hr₀,hcover⟩ := exceptional hm hH he he' hk
  refine ⟨r₀,hr₀,?_⟩
  intro r hr S hs ho hc _
  obtain ⟨D,hD,hb,hvol,hcros⟩ := hcover r hr S hs
  exact ⟨D,hD,measure_ne_top_of_subset hb measure_ball_lt_top.ne,hvol,
    fun x hz hn => strip hm ho hc hH he ht hz (hcros x hz hn)⟩

theorem plane_cover (hm : 1 ≤ m) (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (ha : InballArea m) {δ : ℝ} (hd : 0 < δ) : Covered (m := m) Plane δ := by
  intro H ρ κ hH hρ hk
  obtain ⟨a,hap,hin⟩ := substantial_ball hm hmono hco ha hd
  obtain ⟨η,he,he',ht,hη⟩ := small_angle hH hρ hap
  obtain ⟨r₀,hr₀,hcover⟩ := exceptional hm hH he he' hk
  refine ⟨max r₀ (max H (4*H/a)),hr₀.trans_le (le_max_left _ _),?_⟩
  intro r hr S hs ho hc hv
  obtain ⟨hr',h₁⟩ := max_le_iff.mp hr
  obtain ⟨hh,h₂⟩ := max_le_iff.mp h₁
  obtain ⟨D,hD,hb,hvol,hcros⟩ := hcover r hr' S hs
  obtain ⟨z,hz⟩ := hin r (hr₀.trans_le hr') S hs ho hc hv
  refine ⟨D,hD,measure_ne_top_of_subset hb measure_ball_lt_top.ne,hvol,?_⟩
  intro x hx hn
  apply plane hm ho hc hH he ht hx
  intro v u hv hu
  by_contra! h
  exact hcros x hx hn ⟨v,u,hv,hu,h,no_opposite (hr₀.trans_le hr') hh hap he hη
    ((div_le_iff₀' hap).mp h₂) hs hz hx hv hu⟩

end Flat

end DrumProof.Grid.Frequency
