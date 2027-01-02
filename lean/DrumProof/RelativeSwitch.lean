-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RelativePassage
public import DrumProof.RelativeRank
public import DrumProof.RelativeAngle
public import DrumProof.RelativeDet
public import DrumProof.RelativeSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ε : ℝ}
    {ι : Type} [Fintype ι]

/-- Relative cost of subtracting one square from the metric. The rank
bound places the phase difference on the correct branch. -/
theorem phase_relative {K : LinearMap.BilinForm ℝ X} (hk : K.IsSymm)
    (he : 0 ≤ ε) (A B : MetricForm X) (u : X →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B.form x y = A.form x y - ε*u x*u y)
    (hu : ∀ x, (u x)^2 ≤ A.form x x) :
    |B.phase hk - A.phase hk| ≤ 2*ε := by
  obtain ⟨b,z,hz,hd⟩ := det_relative A B hk he hB hu
  obtain ⟨r,hr,ha⟩ := phase_det A K hk b
  obtain ⟨s,hs,hb⟩ := phase_det B K hk b
  rw [hb,ha] at hd
  exact relative_angle (phase_single_rank A B hk hB) hr hs he hz hd

/-- Both changes use the same comparison, with absolute value on the
phase. The trace rank can be much larger than the packet list. -/
theorem relative_switch (T A : H →ₗ[ℝ] H)
    (ht : T.IsSymmetric) (ha : A.IsSymmetric)
    (ht' : ∀ v, 0 ≤ ⟪T v,v⟫_ℝ) (ha' : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (u : ι → H →ₗ[ℝ] ℝ)
    (hb : ∀ x y, ⟪A x,y⟫_ℝ = ⟪T x,y⟫_ℝ - ε*∑ i, u i x*u i y)
    (hu : ∀ x, ∑ i, (u i x)^2 ≤ ⟪T x,x⟫_ℝ) (v : V →ₗ[ℝ] H) :
    LimitPassage (traceFamily T v) (traceFamily A v) 0 (2*ε*Fintype.card ι) ∧
    LimitPassage (traceFamily A v) (traceFamily T v) 0 (2*ε*Fintype.card ι) := by
  have hpair (ρ : ℝ) (hρ : 0 < ρ) (P Q : MetricForm (LinearMap.range v))
      (hp : ∀ x y, P.form x y = ⟪T x.val,y.val⟫_ℝ + ρ*⟪x.val,y.val⟫_ℝ)
      (hq : ∀ x y, Q.form x y = ⟪A x.val,y.val⟫_ℝ + ρ*⟪x.val,y.val⟫_ℝ)
      {K : LinearMap.BilinForm ℝ (LinearMap.range v)} (hk : K.IsSymm) :
      |Q.phase hk-P.phase hk| ≤ 2*ε*Fintype.card ι := by
    apply phase_batch hk he he' (phase_relative hk he) P Q
      (fun i => (u i).comp (LinearMap.range v).subtype)
    · intro x y
      rw [hq,hp,hb]
      simp only [LinearMap.comp_apply,Submodule.subtype_apply]
      ring
    intro x
    rw [hp,real_inner_self_eq_norm_sq]
    exact (hu x.val).trans (le_add_of_nonneg_right (by positivity))
  constructor
  · apply switch_of_phase T A ht ha ht' ha'
    intro ρ hρ P Q hp hq K hk
    have h := (abs_le.mp (hpair ρ hρ P Q hp hq hk)).2
    linarith only [h]
  apply switch_of_phase A T ha ht ha' ht'
  intro ρ hρ P Q hp hq K hk
  have h := (abs_le.mp (hpair ρ hρ Q P hq hp hk)).1
  linarith only [h]

theorem LimitPassage.relative_slab {A : H →ₗ[ℝ] H} (T : H →ₗ[ℝ] H)
    (ht : T.IsSymmetric) (ha : A.IsSymmetric)
    (ht' : ∀ v, 0 ≤ ⟪T v,v⟫_ℝ) (ha' : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (u : ι → H →ₗ[ℝ] ℝ)
    (hb : ∀ x y, ⟪A x,y⟫_ℝ = ⟪T x,y⟫_ℝ - ε*∑ i, u i x*u i y)
    (hu : ∀ x, ∑ i, (u i x)^2 ≤ ⟪T x,x⟫_ℝ)
    {v w : V →ₗ[ℝ] H} {E : V → ℝ} {c : ℝ}
    (h : LimitPassage (traceFamily A v) (traceFamily A w) E c) :
    LimitPassage (traceFamily T v) (traceFamily T w) E (c+4*ε*Fintype.card ι) := by
  have hj := relative_switch T A ht ha ht' ha' he he' u hb hu (V := V)
  have hf := (((hj v).1.trans h).trans (hj w).2)
  simp only [zero_add,add_zero] at hf
  exact hf.mono (by linarith)

end DrumProof.Phase.Channel

namespace DrumProof.Grid.Frequency
open Phase.Channel
open scoped InnerProductSpace

theorem TrialSegment.packets {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V] {hv : V ≤ testFunctions F}
    {γ b M J τ l s c ε : ℝ} {L : Mask.Coordinates V}
    {T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1)}
    (h : TrialSegment f hv T Z γ b M J L τ l s c) (ht : Barrier.Cap T)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) {ι : Type} [Fintype ι]
    (u : ι → FourierSpace (d-1) →ₗ[ℝ] ℝ)
    (hb : ∀ x y, ⟪T x,y⟫_ℝ = ⟪hemisphere (d-1) x,y⟫_ℝ - ε*∑ i, u i x*u i y)
    (hu : ∀ x, ∑ i, (u i x)^2 ≤ ⟪hemisphere (d-1) x,x⟫_ℝ) :
    TrialSegment f hv (hemisphere (d-1)) Z γ b M J L τ l s (c + 4*ε*Fintype.card ι) := by
  obtain ⟨ν,hf,ha⟩ := h
  refine ⟨ν,hf,?_⟩
  apply (ha.relative_slab _ (hemisphere_symm _) ht.symm (hemisphere_pos _)
    ht.positive he he' u hb hu).mono
  linarith

end DrumProof.Grid.Frequency
