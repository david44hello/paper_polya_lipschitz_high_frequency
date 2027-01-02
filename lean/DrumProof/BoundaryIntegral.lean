-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryTranslate
public import DrumProof.BoundaryDrop
public import DrumProof.BoundaryGain
public import DrumProof.BoundaryTrace
public import DrumProof.WallForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

open Projection
variable {Y Z : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {p : ι → FourierSpace m} {g s : Finset ι} {τ c : ℝ}
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

def countIntegral (U : Submodule ℝ Y) (F : Y → ℝ) (T : Y →ₗ[ℝ] Y) :=
  ∫ t in Ioi (0:ℝ), (shifted U F T t : ℝ)

def FiniteIndex (U : Submodule ℝ Y) (F : Y → ℝ) (T : Y →ₗ[ℝ] Y) :=
  ∀ t : ℝ, 0 < t → ∃ n, IndexLE U F T t n

def SummableIndex (U : Submodule ℝ Y) (F : Y → ℝ) (T : Y →ₗ[ℝ] Y) :=
  IntegrableOn (fun t => (shifted U F T t : ℝ)) (Ioi 0)

variable (q : Compression Y (FourierSpace m))

omit [FiniteDimensional ℝ Z] in
theorem Bound.compressed (hp : Bound p g)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hτ : 0 < τ) (hc : 0 < c) (hr : ε ≤ c*τ)
    (hL : ∀ v ∈ domain, L v ≤ ⟪q.cut (hemisphere m) v,v⟫_ℝ)
    (hG : ∀ v ∈ domain, 0 < L v → G v^2 ≤ 3*⟪q.cut (hemisphere m) v,v⟫_ℝ)
    (D : Y →ₗ[ℝ] Z) (hd : ∀ v ∈ domain, D v = 0 →
      L v ≤ ‖q.cut (hemisphere m) v‖^2 - c*⟪form p g (q.J v),q.J v⟫_ℝ + τ*ε*G v^2) :
    BoundaryGain domain L G (q.cut (metric p g ε)) (q.cut (hemisphere m))
      (q.cut (form p g)) D ε τ c (finrank ℝ Z) := by
  have ht := hp.cap hε.le (show ε ≤ 1/2 by linarith)
  refine ⟨q.cut_symm ht.symm,q.cut_symm (hemisphere_symm _),q.cut_symm (symmetric _ _),
    ?_,?_,?_,?_,?_,?_,hε,hε',hτ,hc,hr,le_rfl,hL,hG,?_⟩
  · intro v; rw [q.cut_pair]; exact ht.positive _
  · intro v; rw [q.cut_pair]; exact hemisphere_pos _ _
  · intro v; rw [q.cut_pair]; exact positive _ _ _
  · intro v; rw [q.cut_pair,q.cut_pair]; exact hp _
  · intro v; rw [q.cut_pair,← q.norm_ext v]; exact upper _
  · ext v
    simp only [Compression.cut,metric,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,map_sub,map_smul]
  · intro v hv h
    rw [q.cut_pair]
    exact hd v hv h

/-- The raw cost is multiplied by six. The large coefficient on the list
size is paid only for the omitted centers. -/
theorem Bound.integrated (hp : Bound p s) (hg : g ⊆ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hτ : 0 < τ) (hc : 0 < c) (hr : ε ≤ c*τ)
    (hL : ∀ v ∈ domain, L v ≤ ⟪q.cut (hemisphere m) v,v⟫_ℝ)
    (hG : ∀ v ∈ domain, 0 < L v → G v^2 ≤ 3*⟪q.cut (hemisphere m) v,v⟫_ℝ)
    (D : Y →ₗ[ℝ] Z) (hd : ∀ v ∈ domain, D v = 0 →
      L v ≤ ‖q.cut (hemisphere m) v‖^2 - c*⟪form p g (q.J v),q.J v⟫_ℝ + τ*ε*G v^2)
    (hf : FiniteIndex domain L (q.cut (hemisphere m)))
    (hi : SummableIndex domain L (q.cut (hemisphere m))) :
    FiniteIndex domain L (q.cut (metric p s ε)) ∧
    SummableIndex domain L (q.cut (metric p s ε)) ∧
    2*countIntegral domain L (q.cut (metric p s ε)) ≤
      6*countIntegral domain L (q.cut (hemisphere m)) + 96*τ*ε*g.card +
      12*finrank ℝ Z + 48*ε*(s.card - g.card : ℝ) := by
  have hhalf : ε ≤ 1/2 := by linarith
  have ht := hp.cap hε.le hhalf
  have ha := (hp.sub hg).compressed q hε hε' hτ hc hr hL hG D hd
  obtain ⟨hu,hr₁⟩ := metric_rank p g ε
  obtain ⟨hv,hr₂⟩ := cut_rank q (T := metric p g ε) (B := hemisphere m)
  obtain ⟨hw,hr₃⟩ := drop_rank p hg ε
  obtain ⟨hz,hr₄⟩ := cut_rank q (T := metric p s ε) (B := metric p g ε)
  obtain ⟨hi',hs⟩ := ha.integrated (hr₂.trans hr₁) hf hi
  let A := q.cut (metric p g ε)
  let B := q.cut (metric p s ε)
  have hf' : FiniteIndex domain L A := by
    intro t ht
    obtain ⟨n,hn⟩ := hf t ht
    exact ⟨_,perturb_index (B := A) hn⟩
  have hB (v) : 0 ≤ ⟪B v,v⟫_ℝ := by unfold B; rw [q.cut_pair]; exact ht.positive _
  have hA (v) : ⟪A v,v⟫_ℝ ≤ ‖v‖^2 := by
    unfold A
    rw [q.cut_pair,← q.norm_ext v]
    exact (metric_upper p g hε.le _).trans (upper _)
  have hsub (v) : 0 ≤ ⟪(A-B) v,v⟫_ℝ ∧ ⟪(A-B) v,v⟫_ℝ ≤ 2*ε*⟪A v,v⟫_ℝ := by
    have h := hp.drop hε.le hhalf hg (q.J v)
    unfold A B
    simp only [LinearMap.sub_apply,inner_sub_left,q.cut_pair] at h ⊢
    exact h
  have hL' (v) (hv : v ∈ domain) : L v ≤ 2*⟪B v,v⟫_ℝ := by
    refine (hL v hv).trans ?_
    unfold B
    rw [q.cut_pair,q.cut_pair]
    exact hp.lower hε.le hhalf _
  obtain ⟨hfB,hiB,hB'⟩ := boundary_drop_integral (q.cut_symm ht.symm) ha.symmA hB ha.posA
    hA (fun v => (hsub v).1) (fun v => (hsub v).2) hL' hε hε' (hr₄.trans hr₃) hf' hi'
  refine ⟨hfB,hiB,?_⟩
  rw [Nat.cast_sub (Finset.card_le_card hg)] at hB'
  unfold countIntegral
  linarith only [hs,hB']

end Boundary

end DrumProof.Grid.Frequency
