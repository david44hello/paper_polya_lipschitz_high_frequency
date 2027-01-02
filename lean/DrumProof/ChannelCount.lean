-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

private def window (a : ℝ) := (Ioo (0:ℝ) a).indicator (1 : ℝ → ℝ)

private theorem window_integrable (a : ℝ) : Integrable (window a) :=
  (integrableOn_const (by simp : volume (Ioo (0:ℝ) a) ≠ ⊤) (C := (1:ℝ))).integrable_indicator
    measurableSet_Ioo

private theorem window_integral {a : ℝ} (ha : 0 ≤ a) : (∫ x, window a x) = a := by
  rw [window,integral_indicator_one measurableSet_Ioo,volume_real_Ioo,sub_zero,max_eq_left ha]

variable {X : Type} [AddCommGroup X] [Module ℝ X]

section
variable {ι : Type} [Fintype ι] {F B : X → ℝ} (p : Pencil F B ι)

private def angleCount (x : ℝ) := ∑ i, window (angle (p.eig i)) x

private theorem angleCount_integrable : Integrable (angleCount p) :=
  integrable_finsetSum _ fun _ _ => window_integrable _

private theorem angleCount_integral : (∫ x, angleCount p x) = p.phi := by
  unfold angleCount Pencil.phi
  rw [integral_finsetSum _ fun _ _ => window_integrable _]
  exact Finset.sum_congr rfl fun i _ => window_integral (angle_bounds (p.eig i)).1.le

private theorem angleCount_zero {x : ℝ} (hx : x ∉ Ioo (0:ℝ) π) : angleCount p x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn : x ∉ Ioo (0:ℝ) (angle (p.eig i)) :=
    fun h => hx ⟨h.1,h.2.trans (angle_bounds (p.eig i)).2⟩
  exact indicator_of_notMem hn _

private theorem angleCount_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) :
    angleCount p x = p.below (tan (π/2-x)) := by
  rw [angleCount,p.below_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hl,hr⟩ := hx
  have he : x ∈ Ioo (0:ℝ) (angle (p.eig i)) ↔ p.eig i < tan (π/2-x) := by
    rw [mem_Ioo,← arctan_lt_arctan_iff (x := p.eig i),arctan_tan (by linarith) (by linarith)]
    simp only [hl,angle,true_and]
    constructor <;> intro h <;> linarith
  simp [window,Set.indicator,he]

end

variable [FiniteDimensional ℝ X] (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}

/-- Form order on the kernel of D costs at most π per dimension of its target. -/
theorem phase_le_rank {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (L : LinearMap.BilinForm ℝ X) (hk : K.IsSymm) (hl : L.IsSymm)
    (D : X →ₗ[ℝ] Y) (h : ∀ x, D x = 0 → K x x ≤ L x x) :
    A.phase hl ≤ A.phase hk + π * finrank ℝ Y := by
  let p := A.pencil hk
  let q := A.pencil hl
  have count (t : ℝ) : q.below t ≤ p.below t + finrank ℝ Y := by
    let g := ((p.restrict t).prod D).comp (q.includeLow t)
    have inj : Function.Injective g := by
      apply (injective_iff_map_eq_zero g).mpr
      intro x hx
      by_contra hn
      have hi := p.high_energy t (v := q.includeLow t x) (congrArg Prod.fst hx)
      have hd := h (q.includeLow t x) (congrArg Prod.snd hx)
      exact (q.low_energy t hn).not_ge (hi.trans hd)
    simpa [Pencil.below,Module.finrank_prod,Module.finrank_pi] using
      LinearMap.finrank_le_finrank_of_injective inj
  have hi := (window_integrable π).mul_const (finrank ℝ Y : ℝ)
  have hb : ∀ x, angleCount q x ≤ angleCount p x + window π x * (finrank ℝ Y : ℝ) := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) π
    · rw [angleCount_eq q hx,angleCount_eq p hx,window,indicator_of_mem hx,Pi.one_apply,one_mul]
      exact_mod_cast count (tan (π/2-x))
    simp [angleCount_zero q hx,angleCount_zero p hx,window,hx]
  have hm := integral_mono (angleCount_integrable q) ((angleCount_integrable p).add hi) hb
  simp only [Pi.add_apply] at hm
  rw [angleCount_integral,integral_add (angleCount_integrable p) hi,angleCount_integral,
    integral_mul_const,window_integral pi_pos.le] at hm
  exact hm

/-- Increasing the boundary form decreases its phase. -/
theorem phase_anti (L : LinearMap.BilinForm ℝ X) (hk : K.IsSymm) (hl : L.IsSymm)
    (h : ∀ x, K x x ≤ L x x) : A.phase hl ≤ A.phase hk := by
  simpa using phase_le_rank A K L hk hl (0 : X →ₗ[ℝ] (Fin 0 → ℝ)) (fun x _ => h x)

end DrumProof.Phase.Channel
