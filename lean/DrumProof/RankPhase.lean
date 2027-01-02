-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Pencil
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Module MeasureTheory Set
open scoped ENNReal

def angle (x : ℝ) := π/2 - arctan x

theorem angle_bounds (x : ℝ) : 0 < angle x ∧ angle x < π := by
  unfold angle
  constructor <;> linarith [arctan_lt_pi_div_two x,neg_pi_div_two_lt_arctan x]

private def layer (a : ℝ) := (Ioo (0:ℝ) a).indicator (1 : ℝ → ℝ)

private theorem layer_integrable (a : ℝ) : Integrable (layer a) :=
  (integrableOn_const (by simp : volume (Ioo (0:ℝ) a) ≠ ⊤) (C := (1:ℝ))).integrable_indicator
    measurableSet_Ioo

private theorem layer_integral (a : ℝ) : (∫ x, layer a x) = max a 0 := by
  rw [layer,integral_indicator_one measurableSet_Ioo,volume_real_Ioo,sub_zero]

namespace Pencil
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {ι κ : Type} [Fintype ι] [Fintype κ] {K A : X → ℝ} {L B : Y → ℝ}
    (p : Pencil K A ι) (q : Pencil L B κ)

/-- The half-phase of a boundary pencil. -/
def phi := ∑ i, angle (p.eig i)

theorem phi_nonneg : 0 ≤ p.phi :=
  Finset.sum_nonneg fun _ _ => (angle_bounds _).1.le

private def density (x : ℝ) :=
  ∑ i, (layer (min (angle (p.eig i)) (π/2)) x + layer (angle (p.eig i) - π/2) x)

private theorem density_integrable : Integrable p.density :=
  integrable_finsetSum _ fun _ _ => (layer_integrable _).add (layer_integrable _)

private theorem density_mass : (∫ x, p.density x) = p.phi := by
  unfold density phi
  have hi (i : ι) : Integrable (fun x =>
      layer (min (angle (p.eig i)) (π/2)) x + layer (angle (p.eig i) - π/2) x) :=
    (layer_integrable _).add (layer_integrable _)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (layer_integrable _) (layer_integrable _),layer_integral,layer_integral]
  obtain ⟨ha,hb⟩ := angle_bounds (p.eig i)
  rcases le_total (angle (p.eig i)) (π/2) with h | h
  · rw [min_eq_left h,max_eq_left ha.le,max_eq_right (by linarith),add_zero]
  rw [min_eq_right h,max_eq_left (by linarith [pi_pos]),max_eq_left (by linarith)]
  ring

private theorem density_zero {x : ℝ} (hx : x ∉ Ioo (0:ℝ) (π/2)) : p.density x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h := (angle_bounds (p.eig i)).2
  have h₁ : x ∉ Ioo (0:ℝ) (min (angle (p.eig i)) (π/2)) :=
    fun hh => hx ⟨hh.1,hh.2.trans_le (min_le_right _ _)⟩
  have h₂ : x ∉ Ioo (0:ℝ) (angle (p.eig i) - π/2) :=
    fun hh => hx ⟨hh.1,hh.2.trans_le (by linarith)⟩
  simp only [layer,indicator_of_notMem h₁,indicator_of_notMem h₂,add_zero]

theorem below_eq (t : ℝ) :
    (p.below t : ℝ) = ∑ i, if p.eig i < t then (1:ℝ) else 0 := by
  simp [below,Low,Fintype.card_subtype]

private theorem density_eq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) :
    p.density x = p.below (tan (π/2-x)) + (p.below (-tan x) : ℝ) := by
  rw [density,p.below_eq,p.below_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hl,hr⟩ := hx
  have h₁ : x ∈ Ioo (0:ℝ) (min (angle (p.eig i)) (π/2)) ↔ p.eig i < tan (π/2-x) := by
    rw [mem_Ioo,lt_min_iff,← arctan_lt_arctan_iff (x := p.eig i),arctan_tan (by linarith [pi_pos]) (by linarith)]
    simp only [hl,hr,angle,true_and,and_true]
    constructor <;> intro h <;> linarith
  have h₂ : x ∈ Ioo (0:ℝ) (angle (p.eig i) - π/2) ↔ p.eig i < -tan x := by
    rw [mem_Ioo,← arctan_lt_arctan_iff (x := p.eig i),arctan_neg,arctan_tan (by linarith [pi_pos]) hr]
    simp only [hl,angle,true_and]
    constructor <;> intro h <;> linarith
  simp [layer,Set.indicator,h₁,h₂]

/-- A rank bound for simultaneous compression of the boundary form and change of the metric.
Use the same range for the two halves of the angle integral, giving π/2 per dimension. -/
theorem phi_bound (f : Y →ₗ[ℝ] X) (hk : ∀ v, K (f v) = L v)
    (D : Y →ₗ[ℝ] Z) (hD : ∀ v w, D v = D w → B v - A (f v) = B w - A (f w))
    (h0 : B 0 = A 0) :
    q.phi ≤ p.phi + π/2 * finrank ℝ Z := by
  have h := integral_mono q.density_integrable
    (p.density_integrable.add ((layer_integrable (π/2)).mul_const (finrank ℝ Z : ℝ)))
  have hp : ∀ x, q.density x ≤ p.density x + layer (π/2) x * (finrank ℝ Z : ℝ) := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) (π/2)
    · rw [p.density_eq hx,q.density_eq hx,layer,indicator_of_mem hx,Pi.one_apply,one_mul]
      exact_mod_cast p.paired_count q f hk D hD h0
        (tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.2]) (by linarith [hx.1]))
        (tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)
    simp [p.density_zero hx,q.density_zero hx,layer,hx]
  specialize h hp
  simp only [Pi.add_apply] at h
  rw [q.density_mass,integral_add p.density_integrable
    ((layer_integrable (π/2)).mul_const _),p.density_mass,integral_mul_const,layer_integral,
    max_eq_left (by linarith [pi_pos])] at h
  exact h

theorem phi_compression (f : Y →ₗ[ℝ] X) (hk : ∀ v, K (f v) = L v)
    (ha : ∀ v, A (f v) = B v) : q.phi ≤ p.phi := by
  have h0 := ha 0
  rw [map_zero] at h0
  simpa using p.phi_bound q f hk (0 : Y →ₗ[ℝ] (Fin 0 → ℝ))
    (by intros; simp [ha]) h0.symm

end Pencil
end DrumProof.Phase
