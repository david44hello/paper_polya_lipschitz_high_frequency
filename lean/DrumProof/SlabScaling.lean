-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
public import DrumProof.ScaleBody
public import DrumProof.ConvexUniform
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Grid.Frequency
open scoped ContDiff

variable {d : ℕ}

/-- The long-body surface estimate for strict trials at unit energy. -/
def UnitLong (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < Real.pi * weyl (d-1) / 4 →
    ∃ J : ℝ, 0 < J ∧ ∀ U : Set (E d), Body U → J ≤ inradius U →
      J ≤ Metric.diam U / inradius U → ∀ n : ℕ, Trial U 1 n →
        (Real.pi * weyl (d-1) / 4 - ε) * surface U ≤
          Real.pi * weyl d * vol U - Real.pi * n

/-- Dilation sends the trial energy threshold to one and preserves the aspect ratio. -/
theorem slab_errors (hd : 3 ≤ d) (h : UnitLong d) : SlabErrors d := by
  intro η hη
  have hd' : 1 ≤ d := by omega
  have hw := mul_pos Real.pi_pos (weyl_pos (d-1))
  let ε := min (Real.pi * η) (Real.pi * weyl (d-1) / 8)
  have hε : ε < Real.pi * weyl (d-1) / 4 :=
    (min_le_right _ _).trans_lt (by linarith only [hw])
  obtain ⟨J,hJ,hunit⟩ := h ε (by unfold ε; positivity) hε
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro D hD
  refine ⟨J,hJ,?_⟩
  intro U hU hA k hk n hn
  have hr := hU.inradius_pos hd'
  have hkp := pos_of_mul_pos_left (hJ.trans_le hk) hr.le
  have htrial : Trial (dilateSet k U) 1 n := by
    obtain ⟨V,hfin,hV,hN,hE⟩ := hn
    let L : V →ₗ[ℝ] (E d → ℝ) :=
      { toFun := fun v => spread k v.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hi : Function.Injective L := by
      intro u v huv
      apply Subtype.ext
      funext x
      have hx : u.val (k⁻¹ • k • x) = v.val (k⁻¹ • k • x) := congrFun huv (k • x)
      rwa [inv_smul_smul₀ hkp.ne'] at hx
    have ht (v : V) : spread k v.val ∈ testFunctions (dilateSet k U) := by
      have hv := hV v.property
      have hs : ContDiff ℝ ∞ (fun x : E d => k⁻¹ • x) :=
        (contDiff_const (c := k⁻¹)).smul contDiff_id
      exact ⟨hv.1.comp hs, hv.2.1.comp_smul (inv_ne_zero hkp.ne'),
        fun _ hx => hv.2.2 (tsupport_comp_subset_preimage v.val hs.continuous hx)⟩
    refine ⟨LinearMap.range L,inferInstance,?_,(LinearMap.finrank_range_of_inj hi).trans hN,?_⟩
    · rintro _ ⟨v,rfl⟩
      exact ht v
    rintro _ ⟨v,rfl⟩ hv
    have hv' : v.val ≠ 0 := fun hz => hv (by rw [show v = 0 from Subtype.ext hz,map_zero])
    have he {S : Set (E d)} {u : E d → ℝ} (hu : u ∈ testFunctions S) :
        energy u = ∑ i, mass (pd i u) := by
      unfold energy gradSq mass
      rw [integral_finsetSum _ fun i _ => test_sq_integrable (partial_test hu i)]
    have hm : mass (spread k v.val) = k^d * mass v.val := by
      simpa using spread_mass hkp 1 v.val
    change energy (spread k v.val) < 1 * mass (spread k v.val)
    rw [one_mul,hm,he (ht v)]
    simp_rw [spread_pd,spread_mass hkp]
    rw [← Finset.mul_sum,← Finset.mul_sum,← he (hV v.property),inv_pow,
      inv_mul_lt_iff₀ (sq_pos_of_pos hkp),mul_left_comm (k^2)]
    exact mul_lt_mul_of_pos_left (hE _ v.property hv') (pow_pos hkp d)
  have hs := hunit _ (body_scale hU hkp) (by rwa [inradius_scale hd' hU hkp])
    (by rwa [diam_scale hU hkp,inradius_scale hd' hU hkp,mul_div_mul_left _ _ hkp.ne']) n htrial
  rw [surface_scale hd' hU hkp,vol_dilateSet hkp] at hs
  have hS := mul_nonneg (surface_nonneg U) (pow_nonneg hkp.le (d-1))
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · apply le_of_mul_le_mul_left _ Real.pi_pos
    have hsmall : ε ≤ Real.pi * η := min_le_left _ _
    linarith only [hs,mul_le_mul_of_nonneg_right hsmall hS]
  · have hD' := one_pos.trans_le hD
    have hA' := hJ.trans_le hA
    positivity

end DrumProof.LongSlab
