-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Robin
public import DrumProof.Conservation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Module Set Morse MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator ComplexOrder

variable {V : Type} [AddCommGroup V] [Module ℝ V] {b c : Boundary V}
    {n : ℕ} {H : Type} [AddCommGroup H] [Module ℝ H] {D A : H → ℝ}

def correction (p : Pencil D A (Fin n)) : Mat n :=
  diagonal fun i => (max (-p.eig i) 0 : ℝ)

theorem correction_positive (p : Pencil D A (Fin n)) : (correction p).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩

theorem correction_cost [FiniteDimensional ℝ H] (p : Pencil D A (Fin n)) :
    (trace (correction p)).re =
      ∫ s in Ioi (0:ℝ), (positiveIndex (fun v => -D v - s * A v) : ℝ) := by
  rw [p.speed_trace,correction,trace_diagonal,Complex.re_sum]
  rfl

/-- Data for one regular interval. K and L represent the boundary and potential on the
unit interval in derivative norm. The initial and terminal conditions are expressed in
the eigenbases of the corresponding metric pencils. Interior kernels are sent to real
initial vectors of solutions vanishing at the moving endpoint. -/
structure IntervalData (J : Segment b c) where
  space : Type
  [group : NormedAddCommGroup space]
  [inner : InnerProductSpace ℝ space]
  [complete : CompleteSpace space]
  K : space →L[ℝ] space
  L : space →L[ℝ] space
  boundary_compact : IsCompactOperator K
  potential_compact : IsCompactOperator L
  boundary_symm : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ
  potential_symm : ∀ x y, ⟪L x,y⟫_ℝ = ⟪x,L y⟫_ℝ
  length : ℝ
  pos : 0 < length
  rescale : LinearMap.ker J.out →ₗ[ℝ] space
  injective : Function.Injective rescale
  compare (v : LinearMap.ker J.out) :
    ⟪scaled K L length (rescale v),rescale v⟫_ℝ ≤ length * J.action v v
  dimension : ℕ
  M : Mat dimension
  C : Mat dimension
  metric_pos : M.PosDef
  correction_pos : C.PosSemidef
  P : ℝ → Mat dimension
  X : ℝ → Mat dimension
  momentum : ∀ t ∈ Icc 0 length, HasDerivAt P (-(M+C) * X t) t
  position : ∀ t ∈ Icc 0 length, HasDerivAt X (M * P t) t
  initial : Frame (P 0) (X 0)
  kernel : ∀ t ∈ Ioo 0 length,
    ∃ f : LinearMap.ker (scaled K L t).toLinearMap →ₗ[ℝ] (Fin dimension → ℝ),
      Function.Injective f ∧ ∀ v, X t *ᵥ (fun i => (f v i : ℂ)) = 0
  extra : ℕ
  start : Robin (P 0) (X 0) (b.metric.pencil b.symm).eig (Fin extra)
  finish : Robin (P length) (X length)
    (J.terminal.metric.pencil J.terminal.symm).eig (Fin 0)
  halfAngles : Fin dimension → ℝ → ℝ
  lifts : Lifts P X length halfAngles
  left_labels : Labels (P 0) (X 0) (fun i => halfAngles i 0)
  right_labels : Labels (P length) (X length) (fun i => halfAngles i length)

attribute [instance] IntervalData.group IntervalData.inner IntervalData.complete
namespace IntervalData
variable {J : Segment b c} (r : IntervalData J)

def advance := r.length * ((trace r.M).re + (trace r.C).re)

theorem estimate : ∃ a, J.IndexBound a ∧ π * a + J.terminal.phase ≤ b.phase + r.advance := by
  have he := evolution r.pos r.metric_pos r.correction_pos r.momentum r.position r.initial
  have hf := frame_persists r.pos r.metric_pos r.correction_pos r.momentum r.position r.initial
    (right_mem_Icc.mpr r.pos.le)
  have ht (i) : 0 ≤ r.halfAngles i r.length := by
    have hm : StrictMonoOn (r.halfAngles i) (Icc 0 r.length) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (r.lifts.continuous i)
      rw [interior_Icc]
      exact fun _ h => (r.lifts.rates he h).1 i
    exact (r.lifts.initial i).1.trans (hm (left_mem_Icc.mpr r.pos.le)
      (right_mem_Icc.mpr r.pos.le) r.pos).le
  exact J.interval_transfer r.K r.L r.pos r.boundary_compact r.potential_compact
    r.boundary_symm r.potential_symm r.rescale r.injective r.compare r.kernel he r.lifts
    (initial_phase b r.start r.initial _ r.lifts.initial r.left_labels)
    (final_phase J.terminal r.finish hf _ _ ht r.right_labels)

end IntervalData

/-- Transfer over a finite family of regular intervals. The opening cost charges the rank
of the change on the common trace space, allowing zero spaces on either side. -/
theorem regular_transfer [FiniteDimensional ℝ V] (n : ℕ) (b : ℕ → Boundary V)
    (I : ∀ j, Segment (b j) (b (j+1))) (advance : ℕ → ℝ)
    (hdata : ∀ j < n, ∃ r : IntervalData (I j), r.advance ≤ advance j)
    (hfirst : finrank ℝ (b 0).space = 0)
    (hend : ∀ v, (b 0).value v ≤ (b n).value v)
    (hneg : ∀ v : V, v ≠ 0 → (∑ j ∈ Finset.range n, (I j).energy v) < 0) :
    π * finrank ℝ V ≤ ∑ j ∈ Finset.range n, (advance j + (I j).cost) := by
  have h (j : ℕ) : ∃ a, j < n → (I j).IndexBound a ∧
      π * a + (I j).terminal.phase ≤ (b j).phase + advance j := by
    by_cases hj : j < n
    · obtain ⟨r,hr⟩ := hdata j hj
      obtain ⟨a,ha,he⟩ := r.estimate
      exact ⟨a,fun _ => ⟨ha,he.trans (by gcongr)⟩⟩
    exact ⟨0,fun ht => (hj ht).elim⟩
  choose a ha using h
  exact chain_bound n b I a advance hfirst hend hneg (fun j hj => (ha j hj).1)
    (fun j hj => (ha j hj).2)

end DrumProof.Phase
