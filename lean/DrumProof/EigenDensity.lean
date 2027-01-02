-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallEigen
public import DrumProof.WallDiscard
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

/-- A pointwise density bound on the discarded region controls the trace of
the occupied square root there for every contractive family. -/
theorem eigRoot_density {m N : ℕ} {D K : Set (E m)}
    (hD : MeasurableSet D) (hK : MeasurableSet K) (hf : volume D ≠ ⊤)
    (e : Fin N → sectionSpace hD) (lam : Fin N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {C : ℝ} (hd : ∀ᵐ x ∂volume.restrict (D \ K), ∑ i, ((e i).val x)^2 ≤ C) :
    let J := sectionExtend hD (hD.diff hK) sdiff_subset
    ∀ n (v : Fin n → sectionSpace (hD.diff hK)),
      (∀ a : Fin n → ℝ, ‖∑ i, a i • v i‖^2 ≤ ∑ i, (a i)^2) →
      ∑ i, ⟪Barrier.eigRoot e lam (J (v i)),J (v i)⟫_ℝ ≤ C * vol (D \ K) := by
  intro J n v hv
  have hn (i : Fin N) : ‖sectionRestrict hD (hD.diff hK) (e i)‖^2 =
      ∫ x in D \ K, ((e i).val x)^2 := by
    change ‖mask (hD.diff hK) (e i).val‖^2 = _
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator (hD.diff hK)]
    apply integral_congr_ae
    filter_upwards [mask_ae (hD.diff hK) (e i).val] with x hx
    rw [Real.inner_apply,hx]
    by_cases h : x ∈ D \ K <;> simp [h,sq]
  have hi (i : Fin N) : IntegrableOn (fun x => ((e i).val x)^2) (D \ K) :=
    (Lp.memLp (e i).val).integrable_sq.integrableOn
  simp_rw [Barrier.eigRoot_pair]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ i, ‖sectionRestrict hD (hD.diff hK) (e i)‖^2) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (LowBand.bessel (P := LinearMap.id) v
      (sectionRestrict hD (hD.diff hK) (e i)) hv)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [LinearMap.id_apply,sectionRestrict_extend_inner hD (hD.diff hK) sdiff_subset]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.sqrt_le_one.mpr (max_le (sub_le_self _ (hlam i)) zero_le_one))
  simp_rw [hn]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    (integrableOn_const (measure_ne_top_of_subset sdiff_subset hf)) hd).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  rfl

end DrumProof.Grid.Frequency
