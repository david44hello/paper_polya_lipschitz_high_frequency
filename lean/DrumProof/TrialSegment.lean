-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialTrace
public import DrumProof.NetInterval
public import DrumProof.InterpolationSize
public import DrumProof.TrialExpense
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {V : Submodule ℝ (E d → ℝ)} {hv : V ≤ testFunctions F}
    {γ b M J R τ δ l s r c c' : ℝ} {L : Mask.Coordinates V}
    {T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1)}

def trialAction (f : Frame e) (Z : Set (E d)) (γ M J : ℝ) (L : Mask.Coordinates V)
    (τ l s : ℝ) (z : V) :=
  netInterval f Z γ M J l s z + (s-l)*τ*‖L z‖^2

def TrialSegment (f : Frame e) (hv : V ≤ testFunctions F) (T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1))
    (Z : Set (E d)) (γ b M J : ℝ) (L : Mask.Coordinates V) (τ l s c : ℝ) :=
  TrialPassage e γ b (traceFamily T (axisTrace f hv l)) (traceFamily T (axisTrace f hv s))
    (trialAction f Z γ M J L τ l s) c

theorem TrialSegment.mono (h : TrialSegment f hv T Z γ b M J L τ l s c) (hc : c ≤ c') :
    TrialSegment f hv T Z γ b M J L τ l s c' :=
  TrialPassage.mono h (fun _ => le_rfl) hc

theorem TrialSegment.trans (h : TrialSegment f hv T Z γ b M J L τ l s c)
    (h' : TrialSegment f hv T Z γ b M J L τ s r c') (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hl : l ≤ s) (hs : s ≤ r) :
    TrialSegment f hv T Z γ b M J L τ l r (c+c') := by
  refine TrialPassage.mono (TrialPassage.trans h h' hv) ?_ le_rfl
  intro z
  simp only [trialAction,Pi.add_apply]
  have hx := congrFun (netInterval_add (γ := γ) (M := M) (J := J) f he hz hv hl hs) z
  rw [Pi.add_apply] at hx
  linarith only [hx]

theorem TrialSegment.slab [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere (d-1)))]
    (h : TrialSegment f hv T Z γ b M J L τ l s c) (ht : Barrier.Cap T) :
    TrialSegment f hv (hemisphere (d-1)) Z γ b M J L τ l s
      (c + π * finrank ℝ (LinearMap.range (T-hemisphere (d-1)))) :=
  TrialPassage.slab _ ht.symm (hemisphere_symm _) ht.positive (hemisphere_pos _) h

/-- The mesh tolerance is chosen before the measure or any conditions
on the trial space. The initial negative margin is uniform on V. -/
theorem finish_segments [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) (hV : Negative F Z M V) (hg : 0 < γ) (hb : 0 < b)
    (hm : 0 < M) (hj : √2 ≤ J) (hcut : 3*M ≤ γ*(J^2-1)) (hl : l < s)
    (hdom : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo l s)
    (h : ∀ L : Mask.Coordinates V, ∀ τ : ℝ, 0 < τ →
      TrialSegment f hV.2.1 T Z γ b M J L τ l s c) :
    π * finrank ℝ V ≤ c + potentialRate d M γ J * vol Z := by
  obtain ⟨a,L,ha,hmargin⟩ := trial_margin hV
  let τ := a/2/(s-l)
  have hp := sub_pos.mpr hl
  have hτ : 0 < τ := by unfold τ; positivity
  have heq : (s-l)*τ = a/2 := mul_div_cancel₀ _ hp.ne'
  have hx := h L τ hτ
  unfold TrialSegment at hx
  have h₁ : ¬(sectionAt F f l).Nonempty := fun hn => lt_irrefl l (hdom _ hn).1
  have h₂ : ¬(sectionAt F f s).Nonempty := fun hn => lt_irrefl s (hdom _ hn).2
  rw [axisTrace_zero _ _ _ h₁,axisTrace_zero _ _ _ h₂,traceFamily.zero] at hx
  refine TrialPassage.finish f he hz hV hg hb hm hj hcut hx ?_
  intro z hz'
  have hk := sq_pos_of_pos (norm_pos_iff.mpr (show L z ≠ 0 from
    fun h₀ => hz' (L.injective (h₀.trans (map_zero L).symm))))
  rw [trialAction,netInterval_total f he hz hV.2.1 hdom,heq]
  linarith only [hmargin z,mul_pos ha hk]

end DrumProof.Grid.Frequency
