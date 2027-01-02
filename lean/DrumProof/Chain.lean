-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Action
public import DrumProof.Phase
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Module

/-- The trace of a trial at a cut and the two forms on the trace space. -/
structure Boundary (V : Type) [AddCommGroup V] [Module ℝ V] where
  space : Type
  [add : AddCommGroup space]
  [moduleReal : Module ℝ space]
  [finite : FiniteDimensional ℝ space]
  trace : V →ₗ[ℝ] space
  momentum : LinearMap.BilinForm ℝ space
  symm : momentum.IsSymm
  metric : MetricForm space

attribute [instance] Boundary.add Boundary.moduleReal Boundary.finite

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Boundary
def value (b : Boundary V) (v : V) := b.momentum (b.trace v) (b.trace v)
def phase (b : Boundary V) := b.metric.phase b.symm

theorem phase_zero (b : Boundary V) (h : finrank ℝ b.space = 0) : b.phase = 0 := by
  have hu : IsEmpty (Fin (finrank ℝ b.space)) := by rw [h]; infer_instance
  simp [phase,MetricForm.phase,Pencil.phi]

theorem phase_nonneg (b : Boundary V) : 0 ≤ b.phase := b.metric.phase_nonneg b.symm
end Boundary

/-- An interval with a stationary extension for each final value, and the opening at
its right end. The action includes the left boundary term. -/
structure Segment (b c : Boundary V) where
  paths : Type
  [add : AddCommGroup paths]
  [moduleReal : Module ℝ paths]
  trial : V →ₗ[ℝ] paths
  action : LinearMap.BilinForm ℝ paths
  symm : action.IsSymm
  terminal : Boundary V
  out : paths →ₗ[ℝ] terminal.space
  endpoint (v : V) : out (trial v) = terminal.trace v
  stationary : terminal.space →ₗ[ℝ] paths
  right (y) : out (stationary y) = y
  weak (y x) : action (stationary y) x = terminal.momentum y (out x)
  opening : c.space →ₗ[ℝ] terminal.space
  matching (v : V) : opening (c.trace v) = terminal.trace v
  compression (y) : terminal.momentum (opening y) (opening y) = c.momentum y y

attribute [instance] Segment.add Segment.moduleReal
namespace Segment
variable {b c : Boundary V} (I : Segment b c)

def energy (v : V) := I.action (I.trial v) (I.trial v) - b.value v

def cost : ℝ := π/2 * finrank ℝ (LinearMap.range
  (c.metric.form - I.terminal.metric.form.comp I.opening I.opening))

theorem at_cut : c.phase ≤ I.terminal.phase + I.cost :=
  I.terminal.metric.junction c.metric I.terminal.symm c.symm I.opening I.compression

theorem value_eq (v : V) : I.terminal.value v = c.value v := by
  rw [Boundary.value,← I.matching,I.compression]
  rfl

def IndexBound (a : ℕ) : Prop :=
  ∀ W : Submodule ℝ I.paths, FiniteDimensional ℝ W → W ≤ LinearMap.ker I.out →
    (∀ x ∈ W, x ≠ 0 → I.action x x < 0) → finrank ℝ W ≤ a

theorem impose [FiniteDimensional ℝ V] {a : ℕ} (h : I.IndexBound a) :
    ∃ m ≤ a, ∃ g : V →ₗ[ℝ] (Fin m → ℝ),
      ∀ v, g v = 0 → c.value v - b.value v ≤ I.energy v := by
  obtain ⟨m,hm,g,hg⟩ := interval_constraints I.action I.symm I.terminal.momentum I.out
    I.stationary I.trial I.right I.weak a h
  refine ⟨m,hm,g,fun v hv => sub_le_sub ?_ le_rfl⟩
  rw [← I.value_eq,Boundary.value,← I.endpoint]
  exact hg v hv

end Segment

/-- Iteration with different path and trace spaces at every interval. Only the one-interval
index and phase estimates remain as inputs. The trial form may be indefinite away from V. -/
theorem chain_bound [FiniteDimensional ℝ V] (n : ℕ) (b : ℕ → Boundary V)
    (I : ∀ j, Segment (b j) (b (j+1))) (a : ℕ → ℕ) (advance : ℕ → ℝ)
    (hfirst : finrank ℝ (b 0).space = 0)
    (hend : ∀ v, (b 0).value v ≤ (b n).value v)
    (hneg : ∀ v : V, v ≠ 0 → (∑ j ∈ Finset.range n, (I j).energy v) < 0)
    (hindex : ∀ j < n, (I j).IndexBound (a j))
    (hphase : ∀ j < n, π * a j + (I j).terminal.phase ≤ (b j).phase + advance j) :
    π * finrank ℝ V ≤ ∑ j ∈ Finset.range n, (advance j + (I j).cost) := by
  have h (j : Fin n) := (I j).impose (hindex _ j.isLt)
  choose m hm g hg using h
  have hd : finrank ℝ V ≤ ∑ j ∈ Finset.range n, a j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans (count_constraints m g ?_) (Finset.sum_le_sum fun j _ => hm j)
    intro v hv
    by_contra hn
    have ht : ∑ j ∈ Finset.range n, ((b (j+1)).value v - (b j).value v) ≤
        ∑ j ∈ Finset.range n, (I j).energy v :=
      Finset.sum_le_sum fun j hj => hg ⟨j,Finset.mem_range.mp hj⟩ v (hv _)
    rw [Finset.sum_range_sub (fun j => (b j).value v)] at ht
    exact (hneg v hn).not_ge ((sub_nonneg.mpr (hend v)).trans ht)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) pi_pos.le).trans ?_
  apply telescope n a (fun j => (I j).cost) advance (fun j => (b j).phase)
    ((b 0).phase_zero hfirst) (b n).phase_nonneg
  intro j hj
  linarith only [(I j).at_cut,hphase j hj]

end DrumProof.Phase
