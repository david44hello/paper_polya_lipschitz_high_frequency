-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConstrainedPassage
public import DrumProof.WallDebit
public import DrumProof.TrialMargin
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

variable {d : ℕ} {F Z : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} {γ b M J c r : ℝ}
    {L R U : ℝ → V → ℝ} {A B : V → ℝ}

def middleBill (e : E d) (b : ℝ) (ν : Measure (E d)) (z : V) :=
  b * ∫ y, portion (ringCylinder e (√2)) z.val y ^ 2 ∂ν

def debitRate (d : ℕ) (γ b : ℝ) := (b/γ)*maskRate d

/-- A transfer together with the price of the joint conditions.
The measure is retained until the complete mesh has been assembled. -/
def TrialPassage (e : E d) (γ b : ℝ) (L R : ℝ → V → ℝ) (E : V → ℝ) (c : ℝ) : Prop :=
  ∃ ν : Measure (DrumProof.E d), IsFiniteMeasure ν ∧
    LimitPassage L R (E + middleBill e b ν) (c - debitRate d γ b * ν.real univ)

namespace TrialPassage

theorem mono (h : TrialPassage e γ b L R A c) (ha : ∀ z, A z ≤ B z) (hc : c ≤ r) :
    TrialPassage e γ b L R B r := by
  obtain ⟨ν,hf,ht⟩ := h
  exact ⟨ν,hf,(ht.energy (F := B + middleBill e b ν)
    (fun z => add_le_add (ha z) le_rfl)).mono (sub_le_sub hc le_rfl)⟩

theorem refl (e : E d) (γ b : ℝ) (L : ℝ → V → ℝ) : TrialPassage e γ b L L 0 0 := by
  refine ⟨0,inferInstance,?_⟩
  have he : middleBill (V := V) e b 0 = 0 := by ext; simp [middleBill]
  simp only [he,add_zero,Measure.real,FunLike.coe_zero,Pi.zero_apply,ENNReal.toReal_zero,mul_zero,sub_zero]
  exact LimitPassage.refl L

theorem trans (h : TrialPassage e γ b L R A c) (h' : TrialPassage e γ b R U B r)
    (hv : V ≤ testFunctions F) : TrialPassage e γ b L U (A+B) (c+r) := by
  obtain ⟨ν,hf,ht⟩ := h
  obtain ⟨μ,hg,hu⟩ := h'
  have he : middleBill (V := V) e b (ν+μ) = middleBill e b ν + middleBill e b μ := by
    funext z
    simp only [middleBill,Pi.add_apply]
    rw [integral_add_measure (portion_square (hv z.property) (ring_meas e (√2)) ν)
      (portion_square (hv z.property) (ring_meas e (√2)) μ),mul_add]
  have hvol : (ν+μ).real univ = ν.real univ + μ.real univ := by
    simp [Measure.real,ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top μ _)]
  refine ⟨ν+μ,inferInstance,?_⟩
  rw [he,hvol,add_add_add_comm A B,
    show c+r-debitRate d γ b*(ν.real univ + μ.real univ) =
      c-debitRate d γ b*ν.real univ + (r-debitRate d γ b*μ.real univ) by ring]
  exact ht.trans hu

theorem slab [FiniteDimensional ℝ V] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →ₗ[ℝ] H} (P : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (T-P))]
    (ht : T.IsSymmetric) (hp : P.IsSymmetric)
    (ht' : ∀ z, 0 ≤ ⟪T z,z⟫_ℝ) (hp' : ∀ z, 0 ≤ ⟪P z,z⟫_ℝ)
    {v w : V →ₗ[ℝ] H}
    (h : TrialPassage e γ b (traceFamily T v) (traceFamily T w) A c) :
    TrialPassage e γ b (traceFamily P v) (traceFamily P w) A
      (c + π * finrank ℝ (LinearMap.range (T-P))) := by
  obtain ⟨ν,hf,ht₀⟩ := h
  exact ⟨ν,hf,(ht₀.slab P ht hp ht' hp').mono (by linarith)⟩

def net (_f : Frame e) (Z : Set (E d)) (γ M J : ℝ) (v : V) :=
  energy v.val - mass v.val - γ*(axialKinetic e J v.val + transverseExcess e v.val)
    - 3*M * (∫ y in Z, (portion (belowCylinder e) v.val y)^2)

theorem finish [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) (hv : Negative F Z M V) (hg : 0 < γ) (hb : 0 < b)
    (hm : 0 < M) (hj : √2 ≤ J) (hcut : 3*M ≤ γ*(J^2-1))
    (h : TrialPassage e γ b 0 0 A c)
    (ha : ∀ z : V, z ≠ 0 → A z - net f Z γ M J z + energy z.val - mass z.val -
      M * (∫ y in Z ∩ F, z.val y^2) < 0) :
    π * finrank ℝ V ≤ c + potentialRate d M γ J * vol Z := by
  let _ := hv.1
  obtain ⟨ν,hf,ht⟩ := h
  obtain ⟨n,hn,D,hD⟩ := wall_debit (ν := ν) f he hz hv hg hb hm hj hcut
  refine (ht.finish_on D ?_).trans ?_
  · intro z hv hz
    simp only [Pi.add_apply,middleBill]
    have hh := ha z hz
    unfold net at hh
    linarith only [hh,hD z hv]
  unfold debitRate
  linarith only [hn]

end TrialPassage

end DrumProof.Grid.Frequency
