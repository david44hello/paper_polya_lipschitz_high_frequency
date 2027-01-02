-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.FiniteActivation
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set

set_option autoImplicit false

private theorem sorted_cuts (s : Finset ℝ) (hs : s.Nonempty) :
    ∃ (n : ℕ) (a : ℕ → ℝ), (∀ j ≤ n, a j ∈ s) ∧
      (∀ x ∈ s, x ∈ Icc (a 0) (a n)) ∧
      ∀ j < n, a j < a (j+1) ∧ ∀ x ∈ s, x ≤ a j ∨ a (j+1) ≤ x := by
  have hc := Finset.card_pos.mpr hs
  let n := s.card - 1
  let b (j : ℕ) : Fin s.card := ⟨min j n, by dsimp [n]; omega⟩
  let e := s.orderEmbOfFin rfl
  have he (x : ℝ) (hx : x ∈ s) : ∃ i, e i = x := by
    change x ∈ range (s.orderEmbOfFin rfl)
    rwa [Finset.range_orderEmbOfFin]
  refine ⟨n,fun j => e (b j),fun j _ => s.orderEmbOfFin_mem rfl (b j),?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := he x hx
    constructor <;> apply e.monotone <;> simp only [Fin.le_def,b,n] <;> omega
  intro j hj
  constructor
  · apply e.strictMono
    simp only [Fin.lt_def,b]
    omega
  intro x hx
  obtain ⟨i,rfl⟩ := he x hx
  rcases le_or_gt i.val j with h | h
  · exact Or.inl (e.monotone (by simp only [Fin.le_def,b]; omega))
  · exact Or.inr (e.monotone (by simp only [Fin.le_def,b]; omega))

/-- Add centers of a finite cover so that every gap has length less than δ. -/
private theorem fine_cuts (s : Finset ℝ) (hs : s.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (a : ℕ → ℝ), (∀ x ∈ s, x ∈ Icc (a 0) (a n)) ∧
      (∀ j < n, a j < a (j+1) ∧ a (j+1) - a j < δ) ∧
      ∀ j < n, ∀ x ∈ s, x ≤ a j ∨ a (j+1) ≤ x := by
  classical
  let K := Icc (s.min' hs) (s.max' hs)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨t,ht,hf,hcov⟩ := hK.finite_cover_balls (half_pos hd)
  let u := s ∪ hf.toFinset
  have hsu : s ⊆ u := Finset.subset_union_left
  have hu (x : ℝ) (hx : x ∈ u) : x ∈ K := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨s.min'_le x h,s.le_max' x h⟩
    · exact ht (hf.mem_toFinset.mp h)
  obtain ⟨n,a,ha,hb,hgap⟩ := sorted_cuts u (hs.mono hsu)
  refine ⟨n,a,fun x hx => hb x (hsu hx),?_,fun j hj x hx => (hgap j hj).2 x (hsu hx)⟩
  intro j hj
  obtain ⟨hlt,hsep⟩ := hgap j hj
  refine ⟨hlt,?_⟩
  -- A gap of length at least δ would contain a center covering its midpoint.
  have hl := (hu _ (ha j hj.le)).1
  have hr := (hu _ (ha (j+1) hj)).2
  have hm : (a j + a (j+1)) / 2 ∈ K := by
    constructor <;> linarith only [hl,hr,hlt]
  obtain ⟨z,hz,hball⟩ := mem_iUnion₂.mp (hcov hm)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hball
  rcases hsep z (Finset.mem_union_right _ (hf.mem_toFinset.mpr hz)) with h | h <;>
    linarith only [hball.1,hball.2,h]

/-- Cut all the intervals at their endpoints and refine to mesh less than δ. -/
theorem finite_cuts {d : ℕ} {I : Index d → Set ℝ} (hi : finiteIntervals I)
    (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (a : ℕ → ℝ), a 0 < -|R| ∧ |R| < a n ∧
      (∀ j < n, a j < a (j+1) ∧ a (j+1) - a j < δ) ∧
      (∀ i, I i ⊆ Ioc (a 0) (a n)) ∧
      ∀ j < n, ∀ x ∈ Ioo (a j) (a (j+1)), ∀ y ∈ Ioo (a j) (a (j+1)),
        ∀ i, x ∈ I i ↔ y ∈ I i := by
  classical
  obtain ⟨s,hs⟩ := hi
  let t := insert (-|R|-1) (insert (|R|+1)
    (s.image (fun p => p.2.1) ∪ s.image (fun p => p.2.2)))
  have hl : -|R|-1 ∈ t := by simp [t]
  have hr : |R|+1 ∈ t := by simp [t]
  have ends (p) (hp : p ∈ s) : p.2.1 ∈ t ∧ p.2.2 ∈ t := by
    have h₁ := Finset.mem_image_of_mem (fun q : Index d × ℝ × ℝ => q.2.1) hp
    have h₂ := Finset.mem_image_of_mem (fun q : Index d × ℝ × ℝ => q.2.2) hp
    simp [t,h₁,h₂]
  obtain ⟨n,a,hb,hm,hsep⟩ := fine_cuts t ⟨_,hl⟩ hd
  refine ⟨n,a,?_,?_,hm,?_,?_⟩
  · linarith only [(hb _ hl).1]
  · linarith only [(hb _ hr).2]
  · intro i x hx
    obtain ⟨p,hp,_,hx'⟩ := (hs i x).mp hx
    exact ⟨(hb _ (ends p hp).1).1.trans_lt hx'.1,hx'.2.le.trans (hb _ (ends p hp).2).2⟩
  intro j hj x hx y hy i
  have transfer {v w : ℝ} (hv : v ∈ Ioo (a j) (a (j+1))) (hw : w ∈ Ioo (a j) (a (j+1))) :
      v ∈ I i → w ∈ I i := by
    rw [hs i v,hs i w]
    rintro ⟨p,hp,hi,hv'⟩
    have h₁ := (hsep j hj _ (ends p hp).1).resolve_right (hv'.1.trans hv.2).not_ge
    have h₂ := (hsep j hj _ (ends p hp).2).resolve_left (hv.1.trans hv'.2).not_ge
    exact ⟨p,hp,hi,h₁.trans_lt hw.1,hw.2.trans_le h₂⟩
  exact ⟨transfer hx hy,transfer hy hx⟩

end DrumProof.Grid
