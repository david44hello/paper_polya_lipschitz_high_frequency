-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ExteriorTail
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Phase Projection Real Mask Module
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S A Z : Set (E m)} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {γ C s : ℝ}

/-- Approximation on the core alone, using only inputs with small mass on
the discarded set. This is still an analytic obligation of the paper. -/
def CoreApprox (Z : Set (E m)) (γ C : ℝ) : Prop :=
  ∃ cost : ℝ → ℝ, IntegrableOn cost (Ioc 0 1) ∧ (∫ t in Ioc (0:ℝ) 1, cost t) ≤ C ∧
    ∀ t ∈ Ioc (0:ℝ) 1, ∃ k : ℕ, k ≤ cost t ∧
      ∃ L : sectionSpace hS →ₗ[ℝ] (Fin k → ℝ), ∀ v ∈ core hS, L v = 0 →
        γ*‖(extraMap hS hA v).val‖^2 ≤ 9*control γ Z v^2 →
          8*‖outside hS (v.val - (extraMap hS hA v).val)‖^2 ≤ t*control γ Z v^2

theorem shifted_cap (Z : Set (E m)) (hf : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (ht : 0 < s) (ht' : s ≤ 1)
    {k l n : ℕ} (D : sectionSpace hS →ₗ[ℝ] (Fin k → ℝ))
    (L : sectionSpace hS →ₗ[ℝ] (Fin l → ℝ)) (N : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ))
    (hd : ∀ v ∈ core hS, D v = 0 → γ*‖(extraMap hS hA v).val‖^2 ≤ 9*control γ Z v^2)
    (hl : ∀ v ∈ core hS, L v = 0 → γ*‖(extraMap hS hA v).val‖^2 ≤ 9*control γ Z v^2 →
      8*‖outside hS (v.val - (extraMap hS hA v).val)‖^2 ≤ s*control γ Z v^2)
    (hn : ∀ v, N v = 0 → 72*‖outside hS (extraMap hS hA v).val‖^2 ≤
      γ*s*‖(extraMap hS hA v).val‖^2) :
    shifted (core hS) (sectionForm γ Z) (rawOperator hS) s ≤ k+l+n := by
  apply Nat.sInf_le (s := {i | IndexLE (core hS) (sectionForm γ Z) (rawOperator hS) s i})
  intro W _ hw hh
  let Q := ((D.prod L).prod N).comp W.subtype
  have hi : Function.Injective Q := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he : ((D v.val,L v.val),N v.val) = 0 := hv
    have h₁ := hd v.val (hw v.property) (congrArg Prod.fst (congrArg Prod.fst he))
    have h₂ := hl v.val (hw v.property) (congrArg Prod.snd (congrArg Prod.fst he)) h₁
    have h₃ := hn v.val (congrArg Prod.snd he)
    by_contra h
    exact (hh v.val v.property (fun h' => h (Subtype.ext h'))).not_ge
      (core_suffices hS hA Z hf hg hg' ht ht' (hw v.property) h₁ h₃ h₂)
  simpa [finrank_prod,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

private theorem integrate_cap {d : ℝ → ℝ} (hi : IntegrableOn d (Ioi 0))
    (hz : ∀ t > 1, d t = 0)
    {a b : ℝ → ℝ} (ha : IntegrableOn a (Ioc 0 1)) (hb : Integrable b)
    (hn : 0 ≤ b) {k : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, d t ≤ k + a t + b t) :
    (∫ t in Ioi (0:ℝ), d t) ≤ k + (∫ t in Ioc (0:ℝ) 1, a t) + ∫ t, b t := by
  have hd := hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hd' := hi.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
  have he : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union he measurableSet_Ioi hd hd',
    setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (1:ℝ)) hz,add_zero]
  have hc : IntegrableOn (fun _ => k) (Ioc (0:ℝ) 1) := integrableOn_const (by simp)
  have hca : IntegrableOn (fun t => k+a t) (Ioc (0:ℝ) 1) := hc.add ha
  have hh : IntegrableOn (fun t => k+a t+b t) (Ioc (0:ℝ) 1) := hca.add hb.integrableOn
  apply (setIntegral_mono_on hd hh measurableSet_Ioc h).trans
  rw [integral_add hca hb.integrableOn,integral_add hc ha,setIntegral_const,
    volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]
  exact add_le_add le_rfl (setIntegral_le_integral hb (Eventually.of_forall hn))

/-- Pay for restriction to A and for the extra output by the trace of
its own free metric. The other cost C is for approximation on the core. -/
theorem integrated_index [NeZero m] (hf : volume S ≠ ⊤) (hz : volume Z ≠ ⊤)
    (ha : A ⊆ Z) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hc : CoreApprox hS hA Z γ C) :
    (∫ t in Ioi (0:ℝ), (shifted (core hS) (sectionForm γ Z) (rawOperator hS) t : ℝ)) ≤
      lowCost m * vol Z + C + (72/γ)*(π*weyl (m+1)*vol A) := by
  obtain ⟨a,hi,he,hl⟩ := hc
  obtain ⟨b,hb,hj,hb',hn⟩ := outside_conditions hS hA (measure_ne_top_of_subset ha hz) hg
  obtain ⟨k,hk,D,hD⟩ := deletion_conditions hS hf hA hz ha hg (by linarith)
  have hd (v) (hv : v ∈ core hS) (hv' : D v = 0) :
      γ*‖(extraMap hS hA v).val‖^2 ≤ 9*control γ Z v^2 := by
    rw [extra_eq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hD v hv hv') 2
    rw [mul_pow,div_pow,sq_sqrt hg.le,div_mul_eq_mul_div,le_div_iff₀ hg] at h
    linarith only [h]
  apply le_trans _ (add_le_add (add_le_add hk he) hb'.le)
  refine integrate_cap (index_integrable hS hf hg.le hg' Z) ?_ hi hj hb ?_
  · intro t ht
    have h := Nat.sInf_le (s := {k | IndexLE (core hS) (sectionForm γ Z) (rawOperator hS) t k})
      (index_zero hS hf hg.le hg' Z ht.le)
    change ((sInf _ : ℕ) : ℝ) = 0
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero]
  intro t ht
  obtain ⟨l,hl',L,hL⟩ := hl t ht
  obtain ⟨n,hn',N,hN⟩ := hn t ht.1
  have hx := shifted_cap hS hA Z hf hg hg' ht.1 ht.2 D L N hd hL hN
  have h' := Nat.cast_le (α := ℝ) |>.mpr hx
  rw [Nat.cast_add,Nat.cast_add] at h'
  exact h'.trans (add_le_add (add_le_add le_rfl hl') hn'.ge)

end DrumProof.Grid.Frequency
