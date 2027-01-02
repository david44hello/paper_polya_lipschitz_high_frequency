-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SingularRows
public import DrumProof.WindowCore
public import DrumProof.WallObstacles
public import DrumProof.WallSupport
public import DrumProof.FarDifference
public import DrumProof.SectionResidual
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier

private theorem tail_scale {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/250) (n : ℕ) :
    0 < s^16 ∧ s^16 ≤ 1/2 ∧ 3*s^16 ≤ s^8 ∧
    rankCost n (s^16) ≤ 2^n*logCost n s := by
  have h₈ : s^8 ≤ s := pow_le_of_le_one hs.le (by linarith) (by decide)
  have h₁₆ : s^16 ≤ s := pow_le_of_le_one hs.le (by linarith) (by decide)
  refine ⟨by positivity,by linarith only [h₁₆,hs'],?_,?_⟩
  · rw [show (16:ℕ) = 8+8 by decide,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [h₈,hs'])
  rw [rankCost,logCost,log_pow,abs_mul,Nat.abs_cast,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) n

/-- Strict singular count for the wall form and free multiplier. K contains the
exterior of D and has full wall measure. Its points in D lie in every specified tube. -/
theorem wall_tail (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K D : Set (E m)} (_hK : MeasurableSet K)
      {hD : MeasurableSet D} {σ : Measure (E m)} [IsFiniteMeasure σ] {p : ℝ},
      IsOpen D → volume D ≠ ⊤ → Kᶜ ⊆ D → (∀ᵐ x ∂σ, x ∈ K) →
      (∀ r > 0, D ∩ K ⊆ tube K r) → (∀ r > 0, Bornology.IsBounded (tube K r)) →
      volume (tube K 1) ≠ ⊤ → vol (tube K 1) ≤ p → ∀ w : WallSpectrum hD σ,
      SpectralTail D hD (eigRoot w.e w.modes.v) (m+3) (C*p) (1/250) := by
  obtain ⟨B,L,hB,hL,hLocal⟩ := uniform_local m hm
  have hR : 0 < L+1 := by positivity
  obtain ⟨A,hA,hNear⟩ := near_difference m hm hR
  refine ⟨(A+1400000*B+1)*2^(m+3),by positivity,?_⟩
  intro K D hK hD σ _ p ho hf hi hs hc hb ht hp w s hs₀ hs₁ U hU hu
  have hp' := (vol_nonneg _).trans hp
  obtain ⟨hτ,hτ',hε,hr⟩ := tail_scale hs₀ hs₁ (m+3)
  let τ := s^16
  let h := 1+|log τ|
  have hh : 0 < h := by unfold h; positivity
  let hT := region_measurable hK L τ
  let hV := tube_measurable K ((L+1)*h)
  have hinc : D ∩ region K L τ ⊆ tube K ((L+1)*h) := by
    rintro x ⟨hx,hx'|hx'⟩
    · exact hc _ (by positivity) ⟨hx,hx'⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx'
    refine mem_iUnion₂.mpr ⟨y,hy,ball_subset_ball ?_ hxy⟩
    change L*h ≤ (L+1)*h
    linarith only [hh]
  have hn := hNear ht hp hb hf hτ hτ' w
  have hfar := far_difference (far_of_local hK (hLocal hK ht hp)) hp' hB ho hf w hi hs hτ hτ'
  apply le_trans ((hn.and hfar).rank U ?_)
  · have hb' := mul_le_mul_of_nonneg_left hr
      (show 0 ≤ (A+1400000*B)*p by positivity)
    have hg : 0 ≤ p * (2:ℝ)^(m+3) * logCost (m+3) s :=
      mul_nonneg (by positivity) (zero_le_one.trans (logCost_ge_one _ _))
    linarith only [hb',hg]
  rintro x hx ⟨h₁,h₂⟩
  by_contra he
  apply (not_le_of_gt (hu x hx he))
  have heq : (sectionMetric hD).Q (rootDifference w x) =
      (eigRoot w.e w.modes.v - rawOperator hD) x := by
    rw [rootDifference,map_sub,(sectionMetric hD).left]
    rfl
  rw [← heq]
  apply (section_split hD hT hV hinc (rootDifference w x)).trans
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hε (norm_nonneg x)]

/-- The same singular estimate holds for every row family and copying
margin, with no dependence of the constant on the common slab. -/
theorem row_tail (n : ℕ) : RowTail n := by
  obtain ⟨C,hC,ht⟩ := wall_tail (n+1) (by omega)
  have := copyTubeCost_pos n
  refine ⟨C*(2*copyTubeCost n),1,10,by positivity,zero_lt_one,le_rfl,?_⟩
  intro t _ _ ht' η hη hη' H hH k s hk hs w
  have h₀ : 0 < H := by linarith
  have hz : ∀ᵐ x ∂leftWalls H s, x ∈ obstacles H η s :=
    (leftWalls_frontier h₀ hs hk).mono fun _ hx => Or.inr hx
  let _ := leftWalls_finite H s
  obtain ⟨hf,hp⟩ := obstacles_tube hH hη hη' hs
  have ha := ht obstacles_closed.measurableSet (copied_open H η s)
    (copy_volumes hH hη hη' hs).1 obstacles_compl_subset hz obstacles_cover
    (fun _ hr => obstacles_tube_bounded hH hη hη' hs hr) hf hp w
  rw [mul_assoc C]
  exact fun u hu hu' => ha u hu (hu'.trans ht')

/-- The smooth-trial estimate of B1.2 and the full directional estimate
of B1.1 in every dimension at least two. -/
theorem directional_from_intervals {d : ℕ} (hd : 2 ≤ d) (hi : Slice.LineBound) :
    Potential d ∧ Directional d := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  exact directional_of_tails hi fun j _ => row_tail j

end DrumProof.Grid.Frequency
