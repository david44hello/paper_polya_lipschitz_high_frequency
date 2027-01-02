-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.JointRestriction
public import DrumProof.OpeningTail
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter

variable {V Y S : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : Measure V} [μ.IsAddHaarMeasure]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y]
    {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] {g : S →ₗ[ℝ] V → ℂ}
    {θ : Y → V → ℝ} {J ζ b : ℝ}

def finiteEnergy (μ : Measure V) (J : ℝ) (u : V → ℂ) :=
  ∫ t in finiteBand J, weight (‖t‖^2) * ‖u t‖^2 ∂μ

def finiteOutput (μ : Measure V) (c J : ℝ) (θ : Y → V → ℝ) (u : V → ℂ) :=
  evaluate (μ.restrict (finiteBand J)) c θ u

theorem bounded_maps (ν : Measure Y) [IsFiniteMeasure ν] (c : ℝ) (hj : 1 ≤ J)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, MemLp (g v) 2 μ) :
    ∃ (P : S →ₗ[ℝ] Lp ℂ 2 (μ.restrict (finiteBand J))) (R : S →ₗ[ℝ] Lp ℝ 2 ν),
      (∀ v, ‖P v‖^2 = finiteEnergy μ J (g v)) ∧
      (∀ v, ⇑(R v) =ᵐ[ν] finiteOutput μ c J θ (g v)) ∧
      TraceBound ⊤ P R (boundedCost μ c J * ν.real univ) := by
  have hs : ∀ᵐ t ∂μ.restrict (finiteBand J), 0 < weight (‖t‖^2) := by
    filter_upwards [ae_restrict_mem (finite_measurable J)] with t ht
    unfold weight f high
    rcases ht with hl | hr
    · exact add_pos_of_pos_of_nonneg (sqrt_pos.mpr (lt_max_of_lt_left (by nlinarith [norm_nonneg t])))
        (le_max_right _ _)
    exact add_pos_of_nonneg_of_pos (sqrt_nonneg _) (lt_max_of_lt_left (by linarith [hr.1]))
  have hm : Measurable (fun t : V => weight (‖t‖^2)) := by unfold weight f high; fun_prop
  have hi (v : S) : IntegrableOn (fun t => weight (‖t‖^2) * ‖g v t‖^2) (finiteBand J) μ := by
    have hh := ((hg v).norm.integrable_sq.restrict (s := finiteBand J))
    apply (hh.const_mul (1+J^2)).mono_nonneg
    · exact hm.aestronglyMeasurable.mul hh.aestronglyMeasurable
    · exact hs.mono fun _ h => mul_nonneg h.le (sq_nonneg _)
    filter_upwards [ae_restrict_mem (finite_measurable J)] with t hx
    have h : ‖t‖ ≤ J := hx.elim (fun h => h.le.trans hj) And.right
    change weight (‖t‖^2) * ‖g v t‖^2 ≤ _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold weight f high
    apply add_le_add
    · simp
    exact max_le (by nlinarith [norm_nonneg t]) (sq_nonneg _)
  obtain ⟨P,R,_,hP,hR,h⟩ := band_maps ν c hs hm (finite_integral μ hj) ht hc
    (fun v => ((hg v).restrict _).aestronglyMeasurable) hi
  exact ⟨P,R,hP,hR,h⟩

omit [BorelSpace V] [FiniteDimensional ℝ V] [NormedSpace ℝ V] [Nontrivial V] [μ.IsAddHaarMeasure] in
theorem finiteEnergy_le {u : V → ℂ} (hi : Integrable (fun t => weight (‖t‖^2) * ‖u t‖^2) μ) :
    finiteEnergy μ J u ≤ ∫ t, weight (‖t‖^2) * ‖u t‖^2 ∂μ :=
  setIntegral_le_integral hi (Eventually.of_forall fun _ =>
    mul_nonneg (add_nonneg (sqrt_nonneg _) (le_max_right _ _)) (sq_nonneg _))

/-- The conditions and their cost in the restriction to volume and openings.
The measure also covers just volume if the surface part is empty. -/
theorem opening_restriction (domain : Submodule ℝ S) (c : ℝ) (hj : 1 ≤ J)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v, MemLp (g v) 2 μ)
    (near tail out : S →ₗ[ℝ] Lp ℝ 2 ν) (G : S → ℝ)
    (hζ : 0 < ζ) (hb : 16 ≤ b * ζ^2)
    (hi : ∀ v ∈ domain, Integrable (fun t => weight (‖t‖^2) * ‖g v t‖^2) μ)
    (he : ∀ v ∈ domain, (∫ t, weight (‖t‖^2) * ‖g v t‖^2 ∂μ) + b*‖near v‖^2 ≤ G v ^ 2)
    (hn : ∀ v ∈ domain, 0 ≤ G v)
    (hh : ∀ v ∈ domain, ‖tail v‖ ≤ ζ/4*G v)
    (hs : ∀ v ∈ domain, ∀ᵐ y ∂ν, out v y = finiteOutput μ c J θ (g v) y + near v y + tail v y) :
    ∃ m : ℕ, m * ζ^2 ≤ 4*(boundedCost μ c J * ν.real univ) ∧
      ∃ D : S →ₗ[ℝ] (Fin m → ℝ), ∀ v ∈ domain, D v = 0 → ‖out v‖ ≤ ζ*G v := by
  obtain ⟨P,B,hP,hB,h⟩ := bounded_maps ν c hj ht hc hg
  apply Barrier.opening_conditions P B near tail out G hζ hb _ _ hn hh
  · intro v hv
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (B v + near v) (tail v),Lp.coeFn_add (B v) (near v),
      hB v,hs v hv] with y hy hy' hy'' hz
    rw [hy,Pi.add_apply,hy',Pi.add_apply,hy'']
    exact hz
  · exact fun n v _ => h n v (fun _ => Submodule.mem_top)
  intro v hv
  rw [hP]
  exact (add_le_add (finiteEnergy_le (hi v hv)) le_rfl).trans (he v hv)

end DrumProof.Grid.Frequency
