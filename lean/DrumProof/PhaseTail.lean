-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelList
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

private def tailWindow (a : ℝ) := (Ioo (0:ℝ) a).indicator (1 : ℝ → ℝ)

private theorem tailWindow_integrable (a : ℝ) : Integrable (tailWindow a) :=
  (integrableOn_const (by simp : volume (Ioo (0:ℝ) a) ≠ ⊤) (C := (1:ℝ))).integrable_indicator
    measurableSet_Ioo

private theorem tailWindow_integral {a : ℝ} (ha : 0 ≤ a) : (∫ x, tailWindow a x) = a := by
  rw [tailWindow,integral_indicator_one measurableSet_Ioo,volume_real_Ioo,sub_zero,max_eq_left ha]

variable {X : Type} [AddCommGroup X] [Module ℝ X]

section
variable {ι : Type} [Fintype ι] {F B : X → ℝ} (p : Pencil F B ι)

private def tailCount (x : ℝ) := ∑ i, tailWindow (angle (p.eig i)) x

private theorem tailCount_integrable : Integrable (tailCount p) :=
  integrable_finsetSum _ fun _ _ => tailWindow_integrable _

private theorem tailCount_integral : (∫ x, tailCount p x) = p.phi := by
  unfold tailCount Pencil.phi
  rw [integral_finsetSum _ fun _ _ => tailWindow_integrable _]
  exact Finset.sum_congr rfl fun i _ => tailWindow_integral (angle_bounds (p.eig i)).1.le

private theorem tailCount_zero {x : ℝ} (hx : x ∉ Ioo (0:ℝ) π) : tailCount p x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn : x ∉ Ioo (0:ℝ) (angle (p.eig i)) :=
    fun h => hx ⟨h.1,h.2.trans (angle_bounds (p.eig i)).2⟩
  exact indicator_of_notMem hn _

private theorem angle_iff {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) (t : ℝ) :
    x < angle t ↔ t < tan (π/2-x) := by
  obtain ⟨hl,hr⟩ := hx
  rw [angle,← arctan_lt_arctan_iff (x := t),arctan_tan (by linarith) (by linarith)]
  exact lt_sub_comm

private theorem tailCount_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) :
    tailCount p x = p.below (tan (π/2-x)) := by
  rw [tailCount,p.below_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [tailWindow,Set.indicator,hx.1,angle_iff hx]

end

variable {Y V : Type} [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup V] [Module ℝ V]

/-- A counting comparison through T leaves at most angle T per dimension of X. -/
theorem phase_tail (A : MetricForm X) (B : MetricForm Y)
    {K : LinearMap.BilinForm ℝ X} {L : LinearMap.BilinForm ℝ Y}
    (hk : K.IsSymm) (hl : L.IsSymm) {T : ℝ}
    (h : ∀ t : ℝ, t ≤ T → (A.pencil hk).below t ≤ (B.pencil hl).below t) :
    A.phase hk ≤ B.phase hl + angle T * Module.finrank ℝ X := by
  let p := A.pencil hk
  let q := B.pencil hl
  have hi := (tailWindow_integrable (angle T)).mul_const (finrank ℝ X : ℝ)
  have hb : ∀ x, tailCount p x ≤ tailCount q x + tailWindow (angle T) x * (finrank ℝ X : ℝ) := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) π
    · rw [tailCount_eq p hx,tailCount_eq q hx]
      by_cases ht : x < angle T
      · rw [tailWindow,indicator_of_mem (show x ∈ Ioo (0:ℝ) (angle T) from ⟨hx.1,ht⟩),
          Pi.one_apply,one_mul]
        refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
        have hd : p.below (tan (π/2-x)) ≤ finrank ℝ X := by
          simpa only [Pencil.below,Pencil.Low,Fintype.card_fin] using
            Fintype.card_subtype_le (fun i => p.eig i < tan (π/2-x))
        exact_mod_cast hd
      have hn : x ∉ Ioo (0:ℝ) (angle T) := fun h' => ht h'.2
      rw [tailWindow,indicator_of_notMem hn,zero_mul,add_zero]
      exact_mod_cast h _ (le_of_not_gt (mt (angle_iff hx T).mpr ht))
    have hn : x ∉ Ioo (0:ℝ) (angle T) :=
      fun h' => hx ⟨h'.1,h'.2.trans (angle_bounds T).2⟩
    simp [tailCount_zero p hx,tailCount_zero q hx,tailWindow,hn]
  have hm := integral_mono (tailCount_integrable p) ((tailCount_integrable q).add hi) hb
  simp only [Pi.add_apply] at hm
  rw [tailCount_integral,integral_add (tailCount_integrable q) hi,tailCount_integral,
    integral_mul_const,tailWindow_integral (angle_bounds T).1.le] at hm
  exact hm

/-- The total tail allowance can be made arbitrarily small in fixed dimension. -/
theorem small_angle (n : ℕ) {δ : ℝ} (hd : 0 < δ) : ∃ T : ℝ, angle T * n ≤ δ := by
  have ha : Tendsto angle atTop (𝓝 0) := by
    have ht := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
    unfold angle
    simpa only [sub_self] using ht.const_sub (π/2)
  have hn : Tendsto (fun T => angle T * n) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul_const (n : ℝ)
  exact (hn.eventually (ge_mem_nhds hd)).exists

end DrumProof.Phase.Channel
