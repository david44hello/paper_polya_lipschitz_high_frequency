-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalSlice
public import DrumProof.IntervalMeasure
public import DrumProof.FiniteCuts
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

/-- A cut at each activation endpoint, with a sample at any admissible
point of each open cell. The partition is chosen before the samples. -/
structure Partition {d : ℕ} (F : Set (E d)) {e : E d} (f : Frame e)
    (I : Index d → Set ℝ) (H α : ℝ) (p : ℝ → ℝ)
    (V : Submodule ℝ (E d → ℝ)) where
  n : ℕ
  a : ℕ → ℝ
  step : ∀ j < n, a j < a (j+1)
  cover : ∀ i, I i ⊆ Ioc (a 0) (a n)
  domain : ∀ t, (sectionAt F f t).Nonempty → t ∈ Ioo (a 0) (a n)
  fixed : ∀ j < n, ∀ x ∈ Ioo (a j) (a (j+1)), ∀ y ∈ Ioo (a j) (a (j+1)),
    ∀ i, x ∈ I i ↔ y ∈ I i
  sample : ∀ j < n, ∀ t ∈ Ioo (a j) (a (j+1)), HeightControl F f H t (p t) →
    Nonempty (PhysicalSlice F f I H α (a j) (a (j+1)) t (p t) V)

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {V : Submodule ℝ (E d → ℝ)} {H α γ ε q r A J M : ℝ} {p x : ℝ → ℝ}

theorem fine_partition [FiniteDimensional ℝ V] (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (hh : 0 < H) (ha : 0 < α) (hi : Activation F f H α I)
    (hf : finiteIntervals I) (hv : V ≤ testFunctions F) (p : ℝ → ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ w : Partition F f I H α p V, ∀ j < w.n, w.a (j+1) - w.a j < δ := by
  obtain ⟨κ,hκ,hk⟩ := physical_slices ho hb he hh ha hi hv
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  obtain ⟨n,a,hl,hr,hs,hc,he'⟩ := finite_cuts hf R (lt_min hκ hd)
  have hf' (t : ℝ) (ht : (sectionAt F f t).Nonempty) : t ∈ Ioo (a 0) (a n) := by
    obtain ⟨y,hy⟩ := ht
    have hy' : ‖t • e + f.trans y‖ < R := mem_ball_zero_iff.mp (hR hy)
    have hu := abs_real_inner_le_norm (t • e + f.trans y) e
    rw [inner_add_left,f.orthogonal,add_zero,real_inner_smul_left,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one,mul_one] at hu
    have hx := abs_lt.mp ((hu.trans_lt hy').trans_le (le_abs_self R))
    exact ⟨hl.trans hx.1,hx.2.trans hr⟩
  exact ⟨⟨n,a,fun j hj => (hs j hj).1,hc,hf',he',fun j hj t ht hp =>
    hk _ _ _ _ ht (lt_min_iff.mp (hs j hj).2).1 hp⟩,
    fun j hj => (lt_min_iff.mp (hs j hj).2).2⟩

namespace Partition

variable (w : Partition F f I H α p V)

def width (j : ℕ) := w.a (j+1) - w.a j

def Admissible (x : ℕ → ℝ) : Prop :=
  ∀ j < w.n, x j ∈ Ioo (w.a j) (w.a (j+1)) ∧ HeightControl F f H (x j) (p (x j))

def Slices (x : ℕ → ℝ) :=
  ∀ j : Fin w.n, PhysicalSlice F f I H α (w.a j) (w.a (j.val+1)) (x j) (p (x j)) V

def chooseSlices {x : ℕ → ℝ} (hx : w.Admissible x) : w.Slices x :=
  fun j => Classical.choice (w.sample j j.isLt (x j) (hx j j.isLt).1 (hx j j.isLt).2)

variable [NeZero (d-1)] (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
  (hz : BoxUnion Z) (he : ‖e‖ = 1) (J : ℝ) {x : ℕ → ℝ} (v : w.Slices x)

def atNode (hz : BoxUnion Z) (he : ‖e‖ = 1) (J : ℝ) {x : ℕ → ℝ} (v : w.Slices x)
    (j : Fin w.n) :
    Sample ε q r A (2*α*H^(d-1)) (π*weyl d*vol (sectionAt F f (x j)))
      (activeCount I (x j)) (activeCount (partialTimes F f H I) (x j)) (p (x j)) :=
  let _ := interval_finite hz he f (w.a j) (w.a (j.val+1))
  PhysicalSlice.sample a g (v j) J (intervalMeasure Z f (w.a j) (w.a (j.val+1)))

/-- Summing the low-frequency part of the added potential costs at most
one multiple of its actual volume, independent of mesh and packet size. -/
theorem potential_sum (hm : 0 < M) :
    (∑ j : Fin w.n, w.width j * (4 * (3*M) * (w.atNode a g hz he J v j).u.c)) ≤
      12 * M * |lowCost (d-1)| * vol Z := by
  let c := lowCost (d-1)
  let b := fun j : Fin w.n => (intervalMeasure Z f (w.a j) (w.a (j.val+1))).real univ
  have hs : (∑ j : Fin w.n, w.width j * b j) ≤ vol Z := interval_sum hz he f w.step
  have hpos : 0 ≤ ∑ j : Fin w.n, w.width j * b j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (w.step j j.isLt).le) measureReal_nonneg
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self c) (show 0 ≤ 12*M by positivity))
    hs hpos (by positivity)
  apply le_trans _ hu
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change w.width j * (4 * (3*M) * (c * b j)) ≤ _
  exact le_of_eq (by ring)

end Partition

end DrumProof.Grid.Mask
