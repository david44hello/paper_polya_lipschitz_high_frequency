-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ResolventCost
public import DrumProof.ShrinkMass
public import DrumProof.SmoothShrink
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Barrier
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {δ ε : ℝ}
    {w : WallSpectrum hD σ} {f : sectionSpace hD} {z : w.space}

private theorem shrink_cost (hf : volume D ≠ ⊤) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : Solves w.J δ f z) (he : 0 < ε) (x : core hD) :
    cost w.J δ f z + 2*ε*oneMass (w.J z) ≤
    cost w.J δ f (w.i x) + 4*ε^2*vol D + 2*ε*oneMass f + ‖w.J z - w.J (w.i x)‖^2 := by
  obtain ⟨F,hF,h₀,h₁,h₂,h₃,h₄⟩ := smooth_shrink he
  obtain ⟨y,hy,hq⟩ := shrink_core (σ := σ) hf hF h₀ h₁ h₂ x
  have hmass := shrink_mass hf x.val y.val (w.J z) he (by
    filter_upwards [hy] with t ht
    rw [ht]
    exact h₄ _)
  have hforce := shrink_force hf x.val y.val f (ε := ε) (by
    filter_upwards [hy] with t ht
    rw [ht]
    exact h₃ _)
  have hmin := h.minimizes hd hd' (w.i y)
  unfold cost at hmin ⊢
  rw [w.agree,← w.norm] at hmin ⊢
  simp only [Submodule.subtype_apply] at hmin ⊢
  linarith only [hmass,hforce,hmin,mul_le_mul_of_nonneg_left hq hd.le]

/-- The volume part of the resolvent contracts the integral of the
absolute value. Smooth shrinkers are used only on the dense core.
The extension incurs an error in squared volume norm, tending to zero. -/
theorem wall_contraction (hf : volume D ≠ ⊤) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : Solves w.J δ f z) : oneMass (w.J z) ≤ oneMass f := by
  have hε (ε : ℝ) (he : 0 < ε) : oneMass (w.J z) ≤ oneMass f + 2*ε*vol D := by
    have hc : Continuous (cost w.J δ f) := by unfold cost; fun_prop
    have hh : ∀ y, cost w.J δ f z + 2*ε*oneMass (w.J z) ≤
        cost w.J δ f y + 4*ε^2*vol D + 2*ε*oneMass f + ‖w.J z-w.J y‖^2 :=
      isClosed_property w.dense (isClosed_le continuous_const (by fun_prop))
        (shrink_cost hf hd hd' h he)
    have hh' := hh z
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh'
    apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
    linarith only [hh']
  apply le_of_forall_pos_le_add
  intro b hb
  have hv := vol_nonneg D
  have hp : 0 < 2*vol D + 1 := by linarith
  refine (hε (b/(2*vol D+1)) (div_pos hb hp)).trans (add_le_add le_rfl ?_)
  have ht := div_mul_cancel₀ b hp.ne'
  linarith only [ht,div_pos hb hp]

end DrumProof.Grid.Frequency
