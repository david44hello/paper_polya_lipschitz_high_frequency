-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RankPhase
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Module
open scoped InnerProductSpace

structure MetricForm (X : Type) [AddCommGroup X] [Module ℝ X] where
  form : LinearMap.BilinForm ℝ X
  symm : form.IsSymm
  pos (x) : x ≠ 0 → 0 < form x x

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {K : LinearMap.BilinForm ℝ X} {L : LinearMap.BilinForm ℝ Y}

def diag {V : Type} [AddCommGroup V] [Module ℝ V] (F : LinearMap.BilinForm ℝ V) (x : V) := F x x

namespace MetricForm
variable (A : MetricForm X)

theorem definite (x : X) (h : A.form x x = 0) : x = 0 :=
  by_contra fun hx => (A.pos x hx).ne' h

theorem nondeg : A.form.Nondegenerate :=
  ⟨fun x h => A.definite x (h x),fun x h => A.definite x (h x)⟩

@[instance_reducible] def core : InnerProductSpace.Core ℝ X where
  inner x y := A.form x y
  conj_inner_symm x y := A.symm.eq y x
  re_inner_nonneg x := by
    change 0 ≤ A.form x x
    by_cases hx : x = 0
    · simp [hx]
    exact (A.pos x hx).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite := A.definite

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Diagonalize the boundary form in its actual metric. -/
theorem exists_pencil (hk : K.IsSymm) :
    Nonempty (Pencil (diag K) (diag A.form) (Fin (finrank ℝ X))) := by
  let cd := core A
  let : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ X := InnerProductSpace.ofCore cd.toCore
  let T := (A.form.toDual A.nondeg).symm.toLinearMap.comp K
  have he (x y : X) : ⟪T x,y⟫_ℝ = K x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := A.nondeg) (K x) y
  have hs : T.IsSymmetric := by
    intro x y
    rw [he,real_inner_comm,he,hk.eq]
  let b := hs.eigenvectorBasis rfl
  let e := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ X) → ℝ))
  have pair (x y : X) : ⟪x,y⟫_ℝ = ∑ i, e x i * e y i := by
    rw [← b.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = b.repr x i * b.repr y i
    rw [b.repr_apply_apply,b.repr_apply_apply,real_inner_comm x]
  refine ⟨⟨e,hs.eigenvalues rfl,?_,?_⟩⟩
  · intro x
    change ⟪x,x⟫_ℝ = _
    simp only [pair,sq]
  · intro x
    rw [diag,← he,pair]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : e (T x) i = hs.eigenvalues rfl i * e x i :=
      hs.eigenvectorBasis_apply_self_apply rfl x i
    rw [hx,sq,mul_assoc]

def pencil (hk : K.IsSymm) := Classical.choice (A.exists_pencil hk)

def phase (hk : K.IsSymm) := (A.pencil hk).phi

theorem phase_nonneg (hk : K.IsSymm) : 0 ≤ A.phase hk :=
  (A.pencil hk).phi_nonneg

private theorem rank_cost {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (B : MetricForm Y) (hk : K.IsSymm) (hl : L.IsSymm)
    (f : Y →ₗ[ℝ] X) (h : ∀ y, K (f y) (f y) = L y y)
    (D : Y →ₗ[ℝ] Z) (hD : ∀ x y, D x = D y →
      B.form x x - A.form (f x) (f x) = B.form y y - A.form (f y) (f y)) :
    B.phase hl ≤ A.phase hk + π/2 * finrank ℝ (LinearMap.range D) := by
  refine (A.pencil hk).phi_bound (B.pencil hl) f h D.rangeRestrict ?_ ?_
  · intro x y he
    exact hD x y (congrArg Subtype.val he)
  simp [diag]

omit [FiniteDimensional ℝ Y] in
private theorem same_value (D : LinearMap.BilinForm ℝ Y) (hd : ∀ x y, D x y = D y x)
    {x y : Y} (h : D x = D y) : D x x = D y y := by
  calc
    D x x = D y x := by rw [h]
    _ = D x y := hd y x
    _ = D y y := by rw [h]

/-- Compression and a change at a cut cost at most π/2 per rank on the opening.
No condition on the spectrum or rank of K is needed. -/
theorem junction (B : MetricForm Y) (hk : K.IsSymm) (hl : L.IsSymm)
    (f : Y →ₗ[ℝ] X) (h : ∀ y, K (f y) (f y) = L y y) :
    B.phase hl ≤ A.phase hk + π/2 *
      finrank ℝ (LinearMap.range (B.form - A.form.comp f f)) := by
  let D : LinearMap.BilinForm ℝ Y := B.form - A.form.comp f f
  have hd (x y : Y) : D x y = D y x := by
    change B.form x y - A.form (f x) (f y) = B.form y x - A.form (f y) (f x)
    rw [A.symm.eq,B.symm.eq]
  exact rank_cost A B hk hl f h D (fun _ _ he => same_value D hd he)

theorem compression (B : MetricForm Y) (hk : K.IsSymm) (hl : L.IsSymm)
    (f : Y →ₗ[ℝ] X) (h : ∀ y, K (f y) (f y) = L y y)
    (ha : ∀ y, A.form (f y) (f y) = B.form y y) : B.phase hl ≤ A.phase hk :=
  (A.pencil hk).phi_compression (B.pencil hl) f h ha

end MetricForm
end DrumProof.Phase
