-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Directional
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ}

abbrev Index (d : ℕ) := Fin (d-1) → ℤ

def cube (H : ℝ) (j : Index d) : Set (E (d-1)) :=
  {y | ∀ i, H * j i < y i ∧ y i < H * (j i + 1)}

def occupied (U : Set (E d)) {e : E d} (f : Frame e) (H : ℝ) (j : Index d) (t : ℝ) : ℝ :=
  vol {y ∈ cube H j | t • e + f.trans y ∈ U}

def active (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) (j : Index d) : Set ℝ :=
  {t | α * H^(d-1) < occupied U f H j t}

/-- Distinct components are counted once, including length exactly one. -/
def longRows (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) :
    Set (Index d × Set ℝ) :=
  {p | ∃ t ∈ active U f H α p.1,
    p.2 = connectedComponentIn (active U f H α p.1) t ∧ 1 ≤ volume.real p.2}

def shortTimes (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) (j : Index d) : Set ℝ :=
  {t ∈ active U f H α j | volume.real (connectedComponentIn (active U f H α j) t) < 1}

def massLong (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : ℝ :=
  H^(d-1) * (longRows U f H α).ncard

def massShort (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : ℝ :=
  H^(d-1) * ∑' j, volume.real (shortTimes U f H α j)

def regular (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : Prop :=
  (longRows U f H α).Finite ∧
  Summable (fun j => volume.real (shortTimes U f H α j)) ∧
  ∀ j, volume (shortTimes U f H α j) ≠ ⊤

/-- A finite union of open axis-parallel boxes, in the ambient Euclidean coordinates. -/
def BoxUnion (A : Set (E d)) : Prop :=
  ∃ (s : Finset (E d × E d)), A = ⋃ p ∈ s, {x | ∀ i, p.1 i < x i ∧ x i < p.2 i}

def Negative (F A : Set (E d)) (M : ℝ) (V : Submodule ℝ (E d → ℝ)) : Prop :=
  FiniteDimensional ℝ V ∧ V ≤ testFunctions F ∧
    ∀ u ∈ V, u ≠ 0 → energy u < mass u + M * ∫ x in A ∩ F, (u x)^2

def Gap (F : Set (E d)) (V : Submodule ℝ (E d → ℝ)) : ℝ :=
  weyl d * vol F - (Module.finrank ℝ V : ℝ)

/-- Separate open bounds from Sections B5 and B6. The coefficients of X, Y and W
are fixed before the strength of the potential and its support. -/
def Comparisons (d : ℕ) : Prop :=
  ∃ H α a b A B : ℝ, 10 ≤ H ∧ 0 < α ∧ α < 1/10 ∧
    0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B ∧
    ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ F : Set (E d), IsOpen F → Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 →
      ∃ f : Frame e, regular F f H α ∧
        axial F e 1 ≤ 2 * massLong F f H α + 2 * massShort F f H α + B * transverse F e 1 ∧
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
        a * massLong F f H α - A * massShort F f H α - B * transverse F e 1 -
          D * vol Z ≤ Gap F V ∧
        b * massShort F f H α - B * transverse F e 1 - D * vol Z ≤ Gap F V

def BoxPotential (d : ℕ) (c C : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ F Z : Set (E d), IsOpen F → Bornology.IsBounded F → BoxUnion Z →
    ∀ e : E d, ‖e‖ = 1 → ∀ V, Negative F Z M V →
    c * axial F e 1 - C * transverse F e 1 - D * vol Z ≤ Gap F V

theorem interpolate {a b A B D X Y W Z V Δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    (h₁ : V ≤ 2*X + 2*Y + B*W)
    (h₂ : a*X - A*Y - B*W - D*Z ≤ Δ)
    (h₃ : b*Y - B*W - D*Z ≤ Δ) :
    let w := (A+a)/b
    let c := a / (2*(1+w))
    c*V - (B + c*B)*W - D*Z ≤ Δ := by
  intro w c
  have hw : 0 < w := by unfold w; positivity
  have he : w*b = A+a := div_mul_cancel₀ _ hb.ne'
  have hc : c * (2*(1+w)) = a := div_mul_cancel₀ _ (by positivity)
  have hx := mul_le_mul_of_nonneg_left h₁ ha.le
  have hy := mul_le_mul_of_nonneg_left h₃ hw.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+w) by positivity)
  linarith only [hx,hy,h₂,congrArg (fun t => t*Y) he,congrArg (fun t => t*V) hc,
    congrArg (fun t => t*B*W) hc]

theorem to_box (h : Comparisons d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ BoxPotential d c C := by
  obtain ⟨H,α,a,b,A,B,_,_,_,ha,hb,hA,hB,h⟩ := h
  let c := a/(2*(1+(A+a)/b))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,B+c*B,hc,by positivity,?_⟩
  intro M hM
  obtain ⟨D,hD,hF⟩ := h M hM
  refine ⟨D,hD,?_⟩
  intro F Z ho hf hz e he V hv
  obtain ⟨f,_,hg,hL⟩ := hF F ho hf e he
  obtain ⟨h₁,h₂⟩ := hL Z hz V hv
  exact interpolate ha hb hA hg h₁ h₂

end Grid
end DrumProof
