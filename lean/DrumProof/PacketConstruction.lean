-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskColumns
public import DrumProof.PacketIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open MeasureTheory Set
open scoped InnerProductSpace

variable {m d : ℕ} {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h : ℝ}

def synthesis (u : ι → Wave m) : EuclideanSpace ℝ ι →ₗ[ℝ] Wave m where
  toFun := synth u
  map_add' := by intros; simp [synth,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [synth,mul_smul,Finset.smul_sum]

def analysisMap (u : ι → Wave m) : Wave m →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 fun i => ⟪u i,v⟫_ℝ
  map_add' := by intros; ext; simp [inner_add_right]
  map_smul' := by intros; ext; simp [real_inner_smul_right]

theorem analysis_synthesis (u : ι → Wave m) (hu : Orthonormal ℝ u) (a : EuclideanSpace ℝ ι) :
    analysisMap u (synthesis u a) = a := by
  classical
  ext i
  change ⟪u i,∑ j, a j • u j⟫_ℝ = a i
  simp [inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp hu]

theorem adjoint (u : ι → Wave m) (a : EuclideanSpace ℝ ι) (v : Wave m) :
    ⟪synthesis u a,v⟫_ℝ = ⟪a,analysisMap u v⟫_ℝ := by
  rw [PiLp.inner_apply]
  change ⟪∑ i, a i • u i,v⟫_ℝ = _
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => by
    rw [real_inner_smul_left,Real.inner_apply]; rfl

theorem synthesis_norm (u : ι → Wave m) (hu : Orthonormal ℝ u) (a : EuclideanSpace ℝ ι) :
    ‖synthesis u a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,adjoint,analysis_synthesis u hu,real_inner_self_eq_norm_sq]

theorem analysis_bound (u : ι → Wave m) (hu : Orthonormal ℝ u) (v : Wave m) :
    ‖analysisMap u v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [EuclideanSpace.norm_sq_eq]
  exact hu.sum_inner_products_le v

/-- The unmodified section compression. -/
structure Ambient (m : ℕ) (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  T : Wave m →ₗ[ℝ] Wave m
  symm : T.IsSymmetric
  pos : ∀ x, 0 ≤ ⟪T x,x⟫_ℝ
  contraction : ∀ x, ‖T x‖ ≤ ‖x‖
  J : Y →ₗ[ℝ] Wave m
  Q : Wave m →ₗ[ℝ] Y
  adj : ∀ x y, ⟪Q x,y⟫_ℝ = ⟪x,J y⟫_ℝ
  restrict_bound : ∀ x, ‖Q x‖ ≤ ‖x‖

namespace Columns
variable (w : Columns F f ι H α C h) (z : Ambient (d-1) Y)

def packets : Packets (Wave (d-1)) Y (EuclideanSpace ℝ ι) where
  T := z.T
  symm := z.symm
  pos := z.pos
  J := z.J
  Q := z.Q
  section_adj := z.adj
  restrict_bound := z.restrict_bound
  R := synthesis w.packet
  A := analysisMap w.packet
  packet_adj := adjoint _
  synth a := (synthesis_norm w.packet w.orthonormal a).le
  analyze := analysis_bound w.packet w.orthonormal

theorem normal (a : EuclideanSpace ℝ ι) :
    (w.packets z).A ((w.packets z).R a) = a :=
  analysis_synthesis w.packet w.orthonormal a

theorem basis_column [DecidableEq ι] (i : ι) :
    (w.packets z).R (EuclideanSpace.basisFun ι ℝ i) = w.packet i := by
  rw [EuclideanSpace.basisFun_apply]
  change (∑ j, (EuclideanSpace.single i (1:ℝ) j) • w.packet j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj,zero_smul]
  simp

variable {q r s L G : ℝ}

theorem near (hq : 0 < q)
    (hp : ∀ a, ‖z.T (synth w.u a) - q • synth w.u a‖ ≤ s*‖a‖)
    (hs : s + 2*(1+q)*h ≤ r) : (w.packets z).Near q r :=
  (w.packets z).near_of_change (synth w.u) hq z.contraction hp w.synthesis_change hs

theorem relative (hq : 0 < q) (hs : 0 ≤ s) (hl : 0 ≤ L) (v : Y)
    (hg : ‖z.T (z.J v)‖ ≤ G) (hz : ‖deleted w.region_measurable (z.J v)‖ ≤ L*G)
    (hp : ∀ a, |⟪synth w.u a,z.T (z.J v)-q • z.J v⟫_ℝ| ≤ s*‖a‖*G)
    (hsmall : 2*(s+h*(1+q*L)) ≤ r) :
    ‖(w.packets z).A (z.T (z.J v)) - q • (w.packets z).coeff v‖ ≤ r*G :=
  (w.packets z).relative_of_deletion (synth w.u) (synth w.removed) w.rescale hq
    hs w.error hl v _ hg hz hp w.synthesis_loss (fun a => w.restriction a _) w.rescale_norm
    w.synthesis_eq hsmall

/-- After the restriction on the deleted sets the two relative estimates can be
used directly in the shifted-index proof. -/
theorem estimates {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    {domain : Submodule ℝ Y} {L₀ G₀ : Y → ℝ} {D : Y →ₗ[ℝ] Z} {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hq : 0 < q) (hr : 0 ≤ r) (hr' : r ≤ q)
    (hab : 12*ε^2*q ≤ penalty ε/2) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (h₁ : s + 2*(1+q)*h ≤ r) (h₂ : 2*(s+h*(1+q*L)) ≤ r)
    (hp : ∀ a, ‖z.T (synth w.u a) - q • synth w.u a‖ ≤ s*‖a‖)
    (hform : ∀ v ∈ domain, L₀ v ≤ ⟪z.T (z.J v),z.J v⟫_ℝ)
    (hpos : ∀ v ∈ domain, 0 < L₀ v → (G₀ v)^2 ≤ 3 * ⟪z.T (z.J v),z.J v⟫_ℝ)
    (hcontrol : ∀ v ∈ domain, ‖z.T (z.J v)‖ ≤ G₀ v)
    (hdel : ∀ v ∈ domain, D v = 0 → ‖deleted w.region_measurable (z.J v)‖ ≤ L*G₀ v)
    (hu : ∀ v ∈ domain, ∀ a,
      |⟪synth w.u a,z.T (z.J v)-q • z.J v⟫_ℝ| ≤ s*‖a‖*G₀ v) :
    (w.packets z).Estimates domain L₀ G₀ D ε q r := by
  refine ⟨he,he',hq,hr,hr',hab,w.near z hq hp h₁,?_,?_,?_,?_⟩
  · intro v hv
    rw [Packets.raw_eval]
    exact hform v hv
  · intro v hv h
    rw [Packets.raw_eval]
    exact hpos v hv h
  · intro v hv
    exact (z.restrict_bound _).trans (hcontrol v hv)
  intro v hv hd
  exact w.relative z hq hs hL v (hcontrol v hv) (hdel v hv hd) (hu v hv) h₂

end Columns
/-- Choose the unmasked packet tolerance first. The support size and the bound on
packet height may depend on that choice, but the grid threshold is chosen last. -/
theorem thresholds (d : ℕ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ L : ℝ, 0 ≤ L → ∀ C H : ℝ, 0 < H →
      ∃ h α₀ : ℝ, 0 < h ∧ h ≤ 1/2 ∧ 0 < α₀ ∧ s + 2*(1+q)*h ≤ r ∧
        2*(s+h*(1+q*L)) ≤ r ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ → 2*α*H^(d-1)*C^2 ≤ h^2 := by
  refine ⟨r/4,by positivity,?_⟩
  intro L hl C H hH
  let h := min (1/2) (r/(8*(1+q+q*L)))
  have hh : 0 < h := by unfold h; positivity
  have he : h*(8*(1+q+q*L)) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨h,h^2/(2*H^(d-1)*(C^2+1)),hh,min_le_left _ _,by positivity,?_,?_,?_⟩
  · linarith only [hr,he,mul_nonneg (mul_pos hq hh).le hl]
  · linarith only [hr,he,mul_pos hq hh]
  intro α ha hle
  linarith only [(le_div_iff₀ (by positivity)).mp hle,show 0 < α*H^(d-1) by positivity]

end DrumProof.Grid.Mask
