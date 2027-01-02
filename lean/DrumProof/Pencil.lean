-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Module

/-- Simultaneous coordinates for the boundary form and the positive metric.
The index type may be empty. -/
structure Pencil {X : Type} [AddCommGroup X] [Module ℝ X] (K A : X → ℝ)
    (ι : Type) [Fintype ι] where
  coords : X ≃ₗ[ℝ] (ι → ℝ)
  eig : ι → ℝ
  metric (x) : A x = ∑ i, (coords x i)^2
  energy (x) : K x = ∑ i, eig i * (coords x i)^2

namespace Pencil
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {ι κ : Type} [Fintype ι] [Fintype κ] {K A : X → ℝ} {L B : Y → ℝ}
    (p : Pencil K A ι) (q : Pencil L B κ)

abbrev Low (t : ℝ) := {i // p.eig i < t}

def below (t : ℝ) := Fintype.card (p.Low t)

def restrict (t : ℝ) : X →ₗ[ℝ] (p.Low t → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp p.coords.toLinearMap

def includeLow (t : ℝ) : (p.Low t → ℝ) →ₗ[ℝ] X :=
  p.coords.symm.toLinearMap.comp (LinearMap.pi fun i =>
    if hi : p.eig i < t then LinearMap.proj (⟨i,hi⟩ : p.Low t) else 0)

theorem coord_include (t : ℝ) (x : p.Low t → ℝ) (i : ι) :
    p.coords (p.includeLow t x) i = if hi : p.eig i < t then x ⟨i,hi⟩ else 0 := by
  by_cases h : p.eig i < t <;> simp [includeLow,h]

theorem energy_sub (t : ℝ) (v : X) :
    K v - t * A v = ∑ i, (p.eig i - t) * (p.coords v i)^2 := by
  rw [p.energy,p.metric,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem high_energy (t : ℝ) {v : X} (h : p.restrict t v = 0) :
    t * A v ≤ K v := by
  rw [← sub_nonneg,p.energy_sub]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : p.eig i < t
  · have hz : p.coords v i = 0 := congrFun h ⟨i,hi⟩
    simp [hz]
  exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hi)) (sq_nonneg _)

theorem low_energy (t : ℝ) {x : p.Low t → ℝ} (hx : x ≠ 0) :
    K (p.includeLow t x) < t * A (p.includeLow t x) := by
  rw [← sub_neg,p.energy_sub]
  obtain ⟨⟨i,hi⟩,hne⟩ := Function.ne_iff.mp hx
  refine Finset.sum_neg' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · rw [p.coord_include]
    split
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    simp
  · rw [p.coord_include,dite_eq_left hi]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hi) (sq_pos_of_ne_zero hne)

theorem compression_count (f : Y →ₗ[ℝ] X)
    (hk : ∀ v, K (f v) = L v) (ha : ∀ v, A (f v) = B v) (t : ℝ) :
    q.below t ≤ p.below t := by
  let g := (p.restrict t).comp (f.comp (q.includeLow t))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    by_contra hx'
    have h := p.high_energy t (v := f (q.includeLow t x)) hx
    rw [hk,ha] at h
    exact (q.low_energy t hx').not_ge h
  simpa [below,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

/-- Compare the two signs together. In the kernel of the two restriction maps,
the metric difference is positive on one low subspace and negative on the other.
A single copy of its range therefore pays for both changes. -/
theorem paired_count (f : Y →ₗ[ℝ] X) (hk : ∀ v, K (f v) = L v)
    (D : Y →ₗ[ℝ] Z) (hD : ∀ v w, D v = D w → B v - A (f v) = B w - A (f w))
    (h0 : B 0 = A 0) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    q.below t + q.below (-s) ≤ p.below t + p.below (-s) + finrank ℝ Z := by
  let a := (q.includeLow t).comp (LinearMap.fst ℝ (q.Low t → ℝ) (q.Low (-s) → ℝ))
  let b := (q.includeLow (-s)).comp (LinearMap.snd ℝ (q.Low t → ℝ) (q.Low (-s) → ℝ))
  let g := (((p.restrict t).comp (f.comp a)).prod
    ((p.restrict (-s)).comp (f.comp b))).prod (D.comp (a-b))
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    have h₁ := p.high_energy t (v := f (a x)) (congrArg Prod.fst (congrArg Prod.fst hx))
    have h₂ := p.high_energy (-s) (v := f (b x)) (congrArg Prod.snd (congrArg Prod.fst hx))
    rw [hk] at h₁ h₂
    have h₃ : D (a x - b x) = 0 := congrArg Prod.snd hx
    rw [map_sub,sub_eq_zero] at h₃
    have he := hD _ _ h₃
    have hle : B (b x) - A (f (b x)) ≤ 0 := by
      by_cases hn : x.2 = 0
      · have : b x = 0 := by simp [b,hn]
        simp [this,h0]
      have hlt : L (b x) < -s * B (b x) := q.low_energy (-s) hn
      exact sub_nonpos.mpr (le_of_mul_le_mul_left (by linarith) hs)
    have hz : x.1 = 0 := by
      by_contra hn
      have hlt : L (a x) < t * B (a x) := q.low_energy t hn
      have : A (f (a x)) < B (a x) := lt_of_mul_lt_mul_left (h₁.trans_lt hlt) ht.le
      linarith
    have ha : a x = 0 := by simp [a,hz]
    rw [ha,map_zero,h0,sub_self] at he
    refine Prod.ext hz ?_
    change x.2 = 0
    by_contra hn
    have hlt : L (b x) < -s * B (b x) := q.low_energy (-s) hn
    rw [sub_eq_zero.mp he.symm] at hlt
    exact hlt.not_ge h₂
  simpa [below,Module.finrank_prod,Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective inj

end Pencil
end DrumProof.Phase
