-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Wave
public import DrumProof.GeneratorTrace
public import DrumProof.PositiveMass
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Filter CayleyGraph UnitaryGenerator Set
open Complex (I)
open scoped Matrix.Norms.Operator ComplexOrder Topology Classical

variable {n : ℕ} {P X : ℝ → Mat n} {l : ℝ} {M C : Mat n}

def generator (P X : ℝ → Mat n) (t : ℝ) :=
  (-I) • ((wave P X t)ᴴ * deriv (wave P X) t)

structure Evolution (P X : ℝ → Mat n) (M C : Mat n) (l : ℝ) : Prop where
  frame : ∀ t ∈ Ioo 0 l, Frame (P t) (X t)
  momentum : ∀ t ∈ Ioo 0 l, HasDerivAt P (-(M+C) * X t) t
  position : ∀ t ∈ Ioo 0 l, HasDerivAt X (M * P t) t
  positive : M.PosDef
  correction : C.PosSemidef

theorem Evolution.estimates (h : Evolution P X M C l) {t : ℝ} (ht : t ∈ Ioo 0 l) :
    DifferentiableAt ℝ (wave P X) t ∧ (generator P X t).PosDef ∧
      (trace (generator P X t)).re ≤ 2 * ((trace M).re + (trace C).re) := by
  have he : ∀ᶠ s in 𝓝 t, Frame (P s) (X s) :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h.frame s hs
  obtain ⟨hd,hg⟩ := wave_derivative he (h.momentum t ht) (h.position t ht)
  have hf := h.frame t ht
  rw [generator,hg]
  exact ⟨hd,generator_form_posDef h.positive h.correction,kinetic_trace _ M C
    (cayleyU_spec hf.wronskian hf.independent).2.1 h.correction⟩

theorem crossings_finite {θ : ℝ → ℝ} (hl : 0 < l) (hm : StrictMonoOn θ (Icc 0 l)) :
    (crossings θ l).Finite := by
  let T := (fun m : ℕ => (m:ℝ) * π) '' Iic ⌊θ l / π⌋₊
  have ht : T.Finite := (finite_Iic _).image _
  have ho : crossings θ l ⊆ Icc 0 l := fun _ hx => Ioo_subset_Icc_self hx.1
  refine Set.Finite.of_injOn (f := θ) ?_ (hm.injOn.mono ho) ht
  intro x hx
  have hx' := hm (ho hx) (right_mem_Icc.mpr hl.le) hx.1.2
  obtain ⟨m,hm⟩ := hx.2
  rw [hm] at hx'
  exact ⟨m,Nat.le_floor ((le_div_iff₀ pi_pos).mpr hx'.le),hm.symm⟩

def nullity (X : ℝ → Mat n) (t : ℝ) := Module.finrank ℂ (LinearMap.ker (X t).mulVecLin)

/-- Continuous lifted half-angles and pointwise eigenbases. Rellich continuation and
the associated derivative identities are separate analytic inputs. -/
structure Branches (P X : ℝ → Mat n) (l : ℝ) (θ : Fin n → ℝ → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (θ i) (Icc 0 l)
  initial : ∀ i, θ i 0 ∈ Ico 0 π
  terminal : ∀ i (k : ℕ), θ i l ≠ k * π
  diagonal : ∀ t ∈ Ioo 0 l, ∃ e : Vec n ≃ₗ[ℂ] Vec n,
    ∀ v i, e (wave P X t *ᵥ v) i = turn (θ i t) * e v i

variable {θ : Fin n → ℝ → ℝ}

/-- Sum of dimensions of zero-position solution spaces, including multiple crossings. -/
theorem conjugate_times (hl : 0 < l) (h : Evolution P X M C l) (b : Branches P X l θ)
    (hm : ∀ i, StrictMonoOn (θ i) (Icc 0 l)) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Ioo 0 l ∧ 0 < nullity X x) ∧
      (∑ x ∈ S, nullity X x) = ∑ i, (crossings (θ i) l).ncard := by
  let T := ⋃ i, crossings (θ i) l
  have hf : T.Finite := finite_iUnion fun i => crossings_finite hl (hm i)
  let S := hf.toFinset
  have hS (x : ℝ) : x ∈ S ↔ ∃ i, x ∈ crossings (θ i) l := by simp [S,T]
  have hs (x : ℝ) (hx : x ∈ S) : x ∈ Ioo 0 l := by
    obtain ⟨i,hi⟩ := (hS _).mp hx
    exact hi.1
  have hd (t : ℝ) (ht : t ∈ Ioo 0 l) : nullity X t =
      (Finset.univ.filter fun i => ∃ m : ℕ, θ i t = m * π).card := by
    obtain ⟨e,he⟩ := b.diagonal t ht
    have hi (i) : 0 ≤ θ i t := (b.initial i).1.trans
      (hm i (left_mem_Icc.mpr hl.le) (Ioo_subset_Icc_self ht) ht.1).le
    exact frame_nullity (h.frame t ht) e (fun i => θ i t) hi he
  refine ⟨S,?_,?_⟩
  · intro x
    constructor
    · intro hx
      refine ⟨hs _ hx,?_⟩
      rw [hd x (hs _ hx),Finset.card_pos]
      obtain ⟨i,hi⟩ := (hS _).mp hx
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.2⟩⟩
    rintro ⟨hx,hn⟩
    rw [hd x hx,Finset.card_pos] at hn
    obtain ⟨i,hi⟩ := hn
    exact (hS _).mpr ⟨i,hx,(Finset.mem_filter.mp hi).2⟩
  rw [← sum_crossings θ S hs (fun i _ hx => (hS _).mpr ⟨i,hx⟩)]
  exact Finset.sum_congr rfl (fun x hx => hd _ (hs x hx))

/-- Phase estimate over one interval in the wave coordinates of Proposition 2.3.
The hypotheses on the derivatives concern the lifted branches only. -/
theorem wave_speed (hl : 0 < l) (h : Evolution P X M C l) (b : Branches P X l θ)
    (hm : ∀ i, StrictMonoOn (θ i) (Icc 0 l))
    (ha : ∀ t ∈ Ioo 0 l, HasDerivAt (total θ) ((trace (generator P X t)).re / 2) t) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Ioo 0 l ∧ 0 < nullity X x) ∧
      π * (∑ x ∈ S, nullity X x : ℕ) + ∑ i, remainderAngle (θ i l) ≤
        total θ 0 + l * ((trace M).re + (trace C).re) := by
  obtain ⟨S,hs,he⟩ := conjugate_times hl h b hm
  refine ⟨S,hs,?_⟩
  rw [he]
  apply speed hl θ b.continuous hm b.initial b.terminal
    (fun t ht => (ha t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(ha t ht).deriv]
  linarith only [(h.estimates ht).2.2]

end DrumProof.Phase
