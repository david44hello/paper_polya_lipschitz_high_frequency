-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhaseTail
public import DrumProof.TraceSubspace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X Y V : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] [AddCommGroup V] [Module ℝ V]
    {A : MetricForm X} {B : MetricForm Y} {x : V →ₗ[ℝ] X} {y : V →ₗ[ℝ] Y}
    {S : V → ℝ} {c : ℝ}

/-- Pull a boundary form from a subspace into the full trace space.
On the orthogonal complement the added coefficient T prevents any
new eigenvalue below T. -/
theorem extend_phase (B : MetricForm Y) (U : Submodule ℝ Y)
    {K : LinearMap.BilinForm ℝ U} (hk : K.IsSymm) {δ : ℝ} (hd : 0 < δ) :
    ∃ (L : LinearMap.BilinForm ℝ Y) (hl : L.IsSymm),
      B.phase hl ≤ (restrict_metric B U).phase hk + δ ∧
        ∀ u : U, L u.val u.val = K u u := by
  let A := restrict_metric B U
  obtain ⟨R,hr,hb⟩ := metric_projection B U
  obtain ⟨T,hT⟩ := small_angle (finrank ℝ Y) hd
  let L := K.comp R R + T • (B.form - A.form.comp R R)
  have he (v w : Y) : L v w = K (R v) (R w) + T*(B.form v w - A.form (R v) (R w)) := rfl
  have hl : L.IsSymm := by
    constructor
    intro v w
    rw [he,he,hk.eq (R v) (R w),B.symm.eq v w,A.symm.eq (R v) (R w)]
  refine ⟨L,hl,?_,?_⟩
  · let p := A.pencil hk
    let q := B.pencil hl
    have hc (t : ℝ) (ht : t ≤ T) : q.below t ≤ p.below t := by
      let M := (p.restrict t).comp (R.comp (q.includeLow t))
      have hi : Function.Injective M := by
        apply (injective_iff_map_eq_zero _).mpr
        intro z hz
        by_contra hn
        let v := q.includeLow t z
        have h₁ : t*A.form (R v) (R v) ≤ K (R v) (R v) := p.high_energy t hz
        have h₂ : L v v < t*B.form v v := q.low_energy t hn
        have h₃ : A.form (R v) (R v) ≤ B.form v v := hb v
        rw [he] at h₂
        linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h₃)]
      simpa [Pencil.below,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
    exact (phase_tail B A hl hk hc).trans (add_le_add le_rfl hT)
  intro u
  rw [he,hr]
  change _ + T*(B.form u.val u.val - B.form u.val u.val) = _
  rw [sub_self,mul_zero,add_zero]

/-- The complete price of changing spaces at a cut is zero when the
two metrics agree on the trials. The trace maps need not be onto. -/
theorem PhaseBound.change (h : PhaseBound A x S c)
    (hm : ∀ z, A.form (x z) (x z) = B.form (y z) (y z)) : PhaseBound B y S c := by
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hD⟩ := h _ (half_pos hd)
  let U := LinearMap.range y
  obtain ⟨j,hj,ha⟩ := range_trace A B x y hm
  let L := K.comp j j
  have hl : L.IsSymm := ⟨fun u v => hk.eq (j u) (j v)⟩
  have hq := A.compression (restrict_metric B U) hk hl j (fun _ => rfl) (fun z => ha z z)
  obtain ⟨N,hN,hc',he⟩ := extend_phase B U hl (half_pos hd)
  refine ⟨n,D,N,hN,by linarith only [hn,hq,hc'],?_⟩
  intro z hz
  have h₁ : N (y z) (y z) = K (j (y.rangeRestrict z)) (j (y.rangeRestrict z)) :=
    he (y.rangeRestrict z)
  rw [h₁,hj]
  exact hD z hz

end DrumProof.Phase.Channel
