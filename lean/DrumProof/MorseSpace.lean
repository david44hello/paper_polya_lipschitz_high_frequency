-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Morse
open Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {U : Submodule ℝ E} {a : ℕ}

def Negative (T : E →L[ℝ] E) (U : Submodule ℝ E) : Prop :=
  ∀ x ∈ U, x ≠ 0 → ⟪T x,x⟫_ℝ < 0

def Bound (T : E →L[ℝ] E) (a : ℕ) : Prop :=
  ∀ U : Submodule ℝ E, FiniteDimensional ℝ U → Negative T U → finrank ℝ U ≤ a

theorem bounded_max (h : Bound T a) :
    ∃ U : Submodule ℝ E, FiniteDimensional ℝ U ∧ Negative T U ∧ Bound T (finrank ℝ U) := by
  let S : Set ℕ := {n | ∃ U : Submodule ℝ E, FiniteDimensional ℝ U ∧ Negative T U ∧
    finrank ℝ U = n}
  have hn : S.Nonempty := ⟨_,⊥,inferInstance,by simp [Negative],rfl⟩
  have hb : BddAbove S := by
    refine ⟨a,?_⟩
    rintro _ ⟨V,hv,hn,rfl⟩
    exact h V hv hn
  obtain ⟨V,hv,hn,hd⟩ := Nat.sSup_mem hn hb
  refine ⟨V,hv,hn,?_⟩
  rw [hd]
  exact fun W hw hh => le_csSup hb ⟨W,hw,hh,rfl⟩

theorem negative_extension (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ) (hu : Negative T U)
    {x : E} (hx : x ∈ (U.map T.toLinearMap)ᗮ) (hn : ⟪T x,x⟫_ℝ < 0) :
    Negative T (U ⊔ Submodule.span ℝ {x}) := by
  intro v hv hne
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have h₁ : ⟪T y,x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx _ ⟨y,hy,rfl⟩
  have h₂ : ⟪T x,y⟫_ℝ = 0 := by rw [hs,real_inner_comm,h₁]
  have he : ⟪T (y+r • x), y+r • x⟫_ℝ = ⟪T y,y⟫_ℝ + r^2 * ⟪T x,x⟫_ℝ := by
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,h₁,h₂]
    ring
  rw [he]
  by_cases hy' : y = 0
  · subst y
    have hr : r ≠ 0 := by rintro rfl; simp at hne
    simpa using mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) hn
  exact add_neg_of_neg_of_nonpos (hu y hy hy') (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)

theorem maximal_nonneg [FiniteDimensional ℝ U]
    (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ) (hu : Negative T U)
    (hm : Bound T (finrank ℝ U)) {x : E} (hx : x ∈ (U.map T.toLinearMap)ᗮ) :
    0 ≤ ⟪T x,x⟫_ℝ := by
  by_contra! hn
  have hlt : U < U ⊔ Submodule.span ℝ {x} := by
    refine lt_of_le_not_ge le_sup_left fun hh => ?_
    have hx' : x ∈ U := hh (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    have hz : ⟪T x,x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx _ ⟨x,hx',rfl⟩
    exact hn.ne hz
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    (hm _ inferInstance (negative_extension hs hu hx hn))

/-- A null vector of a nonnegative restriction annihilates that restriction. -/
theorem zero_pair (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (h : ∀ z ∈ U, 0 ≤ ⟪T z,z⟫_ℝ) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hz : ⟪T x,x⟫_ℝ = 0) : ⟪T x,y⟫_ℝ = 0 := by
  by_contra hn
  let t := -(⟪T y,y⟫_ℝ+1)/(2*⟪T x,y⟫_ℝ)
  have ht : t*(2*⟪T x,y⟫_ℝ) = -(⟪T y,y⟫_ℝ+1) := div_mul_cancel₀ _ (by positivity)
  have he : ⟪T y,x⟫_ℝ = ⟪T x,y⟫_ℝ := by rw [hs,real_inner_comm]
  have hh := h _ (U.add_mem (U.smul_mem t hx) hy)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hz,he] at hh
  linarith only [hh,ht]

/-- At most the negative index plus the nullity many linear constraints
are needed for strict positivity. -/
theorem positive_complement [FiniteDimensional ℝ U]
    (hs : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ) (hu : Negative T U)
    (hm : Bound T (finrank ℝ U)) {x : E}
    (hx : x ∈ (U.map T.toLinearMap ⊔ LinearMap.ker T.toLinearMap)ᗮ) (hn : x ≠ 0) :
    0 < ⟪T x,x⟫_ℝ := by
  let W := U.map T.toLinearMap
  have h₁ : x ∈ Wᗮ := Submodule.orthogonal_le (show W ≤ _ from le_sup_left) hx
  have hp (z) (hz : z ∈ Wᗮ) := maximal_nonneg hs hu hm hz
  by_contra! h
  have hz := le_antisymm h (hp _ h₁)
  have ht : T x ∈ Wᗮᗮ :=
    (Submodule.mem_orthogonal' _ _).mpr fun _ hy => zero_pair hs hp h₁ hy hz
  rw [Submodule.orthogonal_orthogonal] at ht
  obtain ⟨u,hu',he⟩ := ht
  change T u = T x at he
  have he' : ⟪T u,u⟫_ℝ = 0 := by
    rw [he,hs,real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp h₁ _ ⟨u,hu',rfl⟩
  have hu0 : u = 0 := by_contra fun hn => (hu u hu' hn).ne he'
  have hk : x ∈ LinearMap.ker T.toLinearMap := by
    change T x = 0
    rw [← he,hu0,map_zero]
  have : ⟪x,x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.mem_sup_right hk)
  exact hn (inner_self_eq_zero.mp this)

theorem bound_complement [FiniteDimensional ℝ U]
    (h : ∀ x ∈ Uᗮ, 0 ≤ ⟪T x,x⟫_ℝ) : Bound T (finrank ℝ U) := by
  intro V _ hv
  have hi : Function.Injective (U.orthogonalProjectionOnto.toLinearMap.comp V.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v he
    by_contra hn
    have hz : v.val ∈ Uᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp he
    exact (hv _ v.property (by simpa using hn)).not_ge (h _ hz)
  exact LinearMap.finrank_le_finrank_of_injective hi

end DrumProof.Phase.Morse
