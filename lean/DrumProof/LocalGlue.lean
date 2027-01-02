-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalTests
public import DrumProof.LocalPass
public import DrumProof.LocalCost
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}

open Flat
variable {δ M : ℝ} {ι : Type}

namespace Tests
variable (d : Tests m δ ι)

def family : (Bool ⊕ (ι ⊕ ι)) → Operator m :=
  Sum.elim (fun j => if j then d.A else d.N) (Sum.elim d.B d.C)

theorem controlled (i) : Controlled (d.family i) := by
  rcases i with (i|i)
  · cases i
    · exact d.cn
    exact d.ca
  rcases i with (i|i)
  · exact d.cb _
  exact d.cc _

variable [Fintype ι]

def totalCost (R : ℝ) (g : RealSpace m) (x : E m) :=
  ∑ i, cost (d.family i) R g x

theorem cost_bounds (R : ℝ) (g : RealSpace m) (x : E m) :
    let z := d.totalCost R g x
    0 ≤ z ∧ cost d.A R g x + cost d.N R g x ≤ 2*z ∧
    (∀ i, cost (d.B i) R g x ≤ z) ∧ (∀ i, cost (d.C i) R g x ≤ z) := by
  intro z
  have h (i) : cost (d.family i) R g x ≤ z :=
    Finset.single_le_sum (f := fun j => cost (d.family j) R g x)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,?_,
    fun i => h (.inr (.inl i)),fun i => h (.inr (.inr i))⟩
  rw [two_mul]
  exact add_le_add (h (.inl true)) (h (.inl false))

theorem absent {W : Set (E m)} (hW : MeasurableSet W) (hd : MeasurableSet D)
    (h : ball x R ⊆ D) (u : RealSpace m) :
    massOn (hW.diff hd) (cut x R u) = 0 := by
  have hz : mask (hW.diff hd) (cut x R u) = 0 := by
    apply Lp.ext
    filter_upwards [mask_ae (hW.diff hd) (cut x R u),
      mask_ae (show MeasurableSet (ball x R) from measurableSet_ball) u,
      Lp.coeFn_zero ℝ 2 (volume : Measure (E m))] with y hy hy' hz
    rw [hy,hz,Pi.zero_apply]
    by_cases hu : y ∈ W \ D
    · rw [indicator_of_mem hu,cut,hy']
      exact indicator_of_notMem (fun h₀ => hu.2 (h h₀)) _
    exact indicator_of_notMem hu _
  simp [massOn,hz]

def Localized (d : Tests m δ ι) (P : Model m) (w M c t a : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ S D : Set (E m), ∀ ho : IsOpen S, volume S ≠ ⊤ →
    ∀ hD : MeasurableSet D, ∀ x : E m, P S (R+M+d.L) d.ρ x →
    ∀ u ∈ core ho.measurableSet, ∀ g : RealSpace m, Signal u.val g →
      let hB : MeasurableSet (ball x R) := measurableSet_ball
      let y := cut x R g
      massOn ((ho.measurableSet.compl.diff hD).inter hB) (d.A y) +
        c*massOn (((tube_measurable S (3*w)).diff hD).inter hB) (d.A y) ≤
        ‖d.N y‖^2 + t/4*‖y‖^2 + (16/a^2)*d.totalCost R g x

/-- The radius is fixed before considering any section, normal or trial.
The sum of costs uses a fixed finite family, even though the particular
operator applied may change with the center of the ball. -/
theorem away [NeZero m] {P : Model m} (ha : 0 < a) (ht : 0 < t)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hM : 0 ≤ M)
    (hcenter : ∀ {S D : Set (E m)} {H R ρ : ℝ}, 0 < R → R ≤ H → 0 < ρ →
      (∀ x, Zone S (2*H) x → x ∉ D → P S (2*H) ρ x) →
        ∀ x : E m, ball x R ⊆ D ∨ P S H ρ x)
    (h : d.Localized P w M c t a) : Away P w c t := by
  let C := 16/a^2 + 2*(4+128/t)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨R,hr,hs⟩ := local_pass (c := c) ht hC d.family d.controlled
  have hL := d.size
  refine ⟨2*(R+M+d.L),d.ρ,by positivity,d.margin,?_⟩
  intro S D ho hf hd h₀ u hu
  obtain ⟨g,hg,hn,hhigh,hA⟩ := d.signal hf hu
  dsimp only
  rw [hA,hA,← hn]
  refine le_trans ?_ (add_le_add hhigh le_rfl)
  apply hs (ho.measurableSet.compl.diff hd.measurableSet)
    ((tube_measurable S (3*w)).diff hd.measurableSet) (d.A g) (d.N g)
  intro x
  obtain ⟨hz,hz',_,_⟩ := d.cost_bounds R g x
  change _ ≤ _ + C*d.totalCost R g x
  rcases hcenter hr (by linarith : R ≤ R+M+d.L) d.margin h₀ x with hbad|hreg
  · rw [absent ho.measurableSet.compl hd.measurableSet hbad,
      absent (tube_measurable S (3*w)) hd.measurableSet hbad,mul_zero,add_zero]
    exact add_nonneg (by positivity) (mul_nonneg hC.le hz)
  have hu' := h R hr S D ho hf hd.measurableSet x hreg u hu g hg
  have he := pass_estimate (ho.measurableSet.compl.diff hd.measurableSet)
    ((tube_measurable S (3*w)).diff hd.measurableSet) ht hc hc' d.A d.N d.na d.nn g x R hu'
  refine he.trans ?_
  unfold C
  linarith only [mul_le_mul_of_nonneg_left hz' (show 0 ≤ 4+128/t by positivity)]

end Tests

end Local

end DrumProof.Grid.Frequency
