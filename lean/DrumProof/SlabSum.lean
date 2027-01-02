-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseSpeed
public import DrumProof.CommonOpening
public import DrumProof.WallSaving
public import DrumProof.LogAllowance
public import DrumProof.MeshReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Phase Grid Real Projection ProjectionLoss MeasureTheory Set
open scoped InnerProductSpace

/-- Terms of the finite section estimate in B4. The trace, band, small-shift
integral and two kinds of restrictions are accounted for separately. -/
structure Terms where
  trace : ℝ
  band : ℝ
  small : ℝ
  rank : ℕ
  aperture : ℕ
  outside : ℕ

def Terms.speed (u : Terms) (t : ℝ) :=
  u.trace + 2*t^5*u.band +
    2*(u.small + t*u.rank + 1/(t^2/1000)*((u.aperture:ℝ)+u.outside))

/-- p controls the boundary and the old ends, v is the extra volume plus the
opening area, z is the volume added to the core, w is the trace of the barrier
metric. Only the coefficient B on v may depend on the width of the extension. -/
structure Fine (u : Terms) (t l K A B p v z w : ℝ) : Prop where
  trace : u.trace ≤ w + K*t*l*p + B*v
  band : 2*t^5*u.band ≤ K*t*l*p + B*v
  small : u.small ≤ K*t*l*p + B*v
  rank : (u.rank : ℝ) ≤ K*l*p
  aperture : 1/(t^2/1000)*u.aperture ≤ B*v
  outside : 1/(t^2/1000)*u.outside ≤ A*z

theorem Fine.bound {u : Terms} {t l K A B p v z w : ℝ} (h : Fine u t l K A B p v z w)
    (ht : 0 < t) : u.speed t ≤ w + 6*K*t*l*p + 6*B*v + 2*A*z := by
  unfold Terms.speed
  linarith only [h.trace,h.band,h.small,mul_le_mul_of_nonneg_left h.rank ht.le,h.aperture,h.outside]

def total (n : ℕ) (len f : ℕ → ℝ) := ∑ i ∈ Finset.range n, len i * f i

/-- Actual transverse operators, finite pencils and interval coordinates behind
one set of terms in the slab sum. The localization, reference tail and trace bounds
must still be realized for the geometric sections. -/
structure Realized {X : Type} [AddCommGroup X] [Module ℝ X] {b₀ b₁ : Boundary X}
    {I : Segment b₀ b₁} (s : IntervalData I) (t : ℝ) (u : Terms) (err : ℝ) where
  D : Grid.Space
  H : Grid.Space
  S : Grid.Space
  K : Grid.Space
  F : Grid.Space
  W : Grid.Space
  p : Compression D.carrier H.carrier
  q : Compression S.carrier H.carrier
  core : Core p q K.carrier
  T : H.carrier →ₗ[ℝ] H.carrier
  [finiteRank : FiniteDimensional ℝ (LinearMap.range (T - q.free))]
  rank : finrank ℝ (LinearMap.range (T - q.free)) = u.rank
  domain : Submodule ℝ S.carrier
  L : S.carrier → ℝ
  G : S.carrier → ℝ
  ζ : ℝ
  c : ℝ
  cap : 0 ≤ c
  small : 3*excess t (t^5) c ζ ≤ (t^2/1000)*t/8
  loc : Localization core T domain L G (t^2/1000) t ζ (t^5) c u.aperture u.outside
  finiteIndex : ∀ x : ℝ, 0 < x → ∃ m, IndexLE domain L (q.cut q.free) x m
  tail : IntegrableOn (fun x => (shifted domain L (q.cut q.free) x : ℝ)) (Ioo 0 t)
  small_eq : (∫ x in Ioo (0:ℝ) t, (shifted domain L (q.cut q.free) x : ℝ)) = u.small
  ι : Type
  b : HilbertBasis ι ℝ S.carrier
  diagonal : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ q.cut T (b i) = m • b i
  trace : HasSum (fun i => ⟪q.cut T (b i),b i⟫_ℝ) u.trace
  N : S.carrier →ₗ[ℝ] S.carrier
  symm : N.IsSymmetric
  positive : ∀ x, 0 ≤ ⟪N x,x⟫_ℝ
  upper : ∀ x, t^5*⟪N x,x⟫_ℝ ≤ 1/2*‖x‖^2
  band : HasSum (fun i => ⟪N (q.cut T (b i)),b i⟫_ℝ) u.band
  P : S.carrier →ₗ[ℝ] F.carrier
  R : S.carrier →ₗ[ℝ] W.carrier
  factor : ∀ v, ‖P v‖^2 = ⟪q.cut q.free v,v⟫_ℝ
  C : ℝ
  M : ℝ
  restriction : LowBand.TraceBound domain P R C
  potential_pos : 0 ≤ M
  U : Submodule ℝ S.carrier
  [finite : FiniteDimensional ℝ U]
  sub : U ≤ domain
  ρ : ℝ
  regularization : 0 ≤ ρ
  loss : ∀ x ∈ U, ‖q.cut T x - U.starProjection (q.cut T x)‖ ≤ ρ * ‖x‖
  J : U →ₗ[ℝ] U
  inverse : ∀ x, J x - compression U (t^5 • N) (J x) = x
  f : Pencil (fun x : U =>
      ⟪J (repaired U (q.cut T) ρ x),repaired U (q.cut T) ρ x⟫_ℝ - L x - M*‖R x‖^2)
      (fun x : U => ⟪repaired U (q.cut T) ρ x,x⟫_ℝ) (Fin s.dimension)
  g : Pencil (fun x : U => -(M*‖R x‖^2))
      (fun x : U => ⟪repaired U (q.cut T) ρ x,x⟫_ℝ) (Fin s.dimension)
  metric_eq : (Matrix.trace s.M).re = LinearMap.trace ℝ U (J.comp (repaired U (q.cut T) ρ))
  perturbation : ℝ
  correction_bound : (Matrix.trace s.C).re ≤ (Matrix.trace (correction f)).re + perturbation
  budget : 6*ρ*finrank ℝ U + 2*(M*C/(t^2/1000)) + perturbation ≤ err

attribute [instance] Realized.finiteRank Realized.finite

theorem Realized.bound {X : Type} [AddCommGroup X] [Module ℝ X] {b₀ b₁ : Boundary X}
    {I : Segment b₀ b₁} {s : IntervalData I} {t err : ℝ} {u : Terms}
    (z : Realized s t u err) (ht : 0 < t) :
    (Matrix.trace s.M).re + (Matrix.trace s.C).re ≤ u.speed t + err := by
  have h := z.loc.speed ht (by positivity) z.cap (by positivity) z.small z.finiteIndex
    z.tail z.b z.diagonal z.trace z.N z.symm z.positive z.upper z.band z.P z.R z.factor
    z.restriction z.potential_pos z.U z.sub z.regularization z.loss z.J z.inverse z.f z.g
  rw [z.rank,z.small_eq] at h
  rw [z.metric_eq,Terms.speed]
  linarith only [h,z.correction_bound,z.budget]

/-- One wall calculation per fine representative. The last inequality uses the
total original ends, enlarged volume and exposed faces, without a spectral term. -/
structure Walls (n : ℕ) (len w : ℕ → ℝ) (allowance : ℝ) where
  c : ℝ
  C : ℝ
  gainPos : 0 < c
  errorPos : 0 < C
  bulk : ℕ → ℝ
  ends : ℕ → ℝ
  faces : ℕ → ℝ
  row : ∀ i < n, ∃ r : Wall c C (ends i) (bulk i), w i = half r.v ∧ faces i = r.faces
  geometry : total n len bulk - wallGain c C*total n len ends +
    2*C*total n len faces ≤ allowance

theorem Walls.bound {n : ℕ} {len w : ℕ → ℝ} {allowance : ℝ}
    (h : Walls n len w allowance) (hl : ∀ i < n, 0 < len i) :
    total n len w ≤ allowance := by
  apply le_trans _ h.geometry
  simp only [total,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨r,hr,hf⟩ := h.row i (Finset.mem_range.mp hi)
  rw [hr,hf]
  linarith only [mul_le_mul_of_nonneg_left (r.bound h.gainPos h.errorPos)
    (hl i (Finset.mem_range.mp hi)).le]

/-- A finite comparison over all the fine intervals. P, W, Z and V are integrated
in the transfer variable. The cost of the cuts is charged to the coarse slabs only.
The quantity budget also pays for the small regularization and potential errors. -/
structure Slabs (X : Type) [AddCommGroup X] [Module ℝ X]
    (t l K A B H volume boundary error additions budget : ℝ) where
  n : ℕ
  m : ℕ
  test : X →ₗ[ℝ] (Fin m → ℝ)
  b : ℕ → Boundary (LinearMap.ker test)
  I : ∀ i, Segment (b i) (b (i+1))
  first : finrank ℝ (b 0).space = 0
  last (v) : (b 0).value v ≤ (b n).value v
  negative (v : LinearMap.ker test) : v ≠ 0 → (∑ i ∈ Finset.range n, (I i).energy v) < 0
  len : ℕ → ℝ
  w : ℕ → ℝ
  p : ℕ → ℝ
  z : ℕ → ℝ
  v : ℕ → ℝ
  err : ℕ → ℝ
  u : ℕ → Terms
  pos : ∀ i < n, 0 < len i
  fine : ∀ i < n, Fine (u i) t l K A B (p i) (v i) (z i) (w i)
  compare : ∀ i < n, ∃ s : IntervalData (I i), s.length = len i ∧
    Nonempty (Realized s t (u i) (err i))
  cuts : Cuts n b I
  costs : π * m + total n len err + cuts.allowance ≤
    A/H * boundary + budget
  walls : Walls n len w (volume + K*(additions + error))
  layers : total n len p ≤ boundary
  margins : total n len z ≤ additions
  openings : total n len v ≤ error

namespace Slabs
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {t l K A B H volume boundary error additions budget : ℝ}
    (g : Slabs X t l K A B H volume boundary error additions budget)

include g in
theorem sum (ht : 0 < t) (hl : 0 ≤ l) (hK : 0 ≤ K) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    π * finrank ℝ X ≤ volume + (6*K*t*l + A/H)*boundary +
      (K+2*A)*additions + (K+6*B)*error + budget := by
  let f := fun i => g.len i * (g.w i + 6*K*t*l*g.p i + 6*B*g.v i + 2*A*g.z i + g.err i)
  have h (i) (hi : i < g.n) : ∃ s : IntervalData (g.I i), s.advance ≤ f i := by
    obtain ⟨s,he,⟨hr⟩⟩ := g.compare i hi
    have hs := hr.bound ht
    refine ⟨s,?_⟩
    rw [IntervalData.advance,he]
    exact mul_le_mul_of_nonneg_left (hs.trans (add_le_add ((g.fine i hi).bound ht) le_rfl))
      (g.pos _ hi).le
  have hx := regular_transfer g.n g.b g.I f h g.first g.last g.negative
  have hr : finrank ℝ (LinearMap.range g.test) ≤ g.m := by
    simpa [finrank_pi] using Submodule.finrank_le (LinearMap.range g.test)
  have hd : π * finrank ℝ X ≤ π*g.m + π * finrank ℝ (LinearMap.ker g.test) := by
    rw [← g.test.finrank_range_add_finrank_ker,Nat.cast_add,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) pi_pos.le) le_rfl
  have he : ∑ i ∈ Finset.range g.n, f i = total g.n g.len g.w +
      (6*K*t*l) * total g.n g.len g.p + (6*B) * total g.n g.len g.v +
      (2*A) * total g.n g.len g.z + total g.n g.len g.err := by
    simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f; ring
  rw [Finset.sum_add_distrib,he] at hx
  linarith only [hx,hd,g.costs,g.cuts.cost,g.walls.bound g.pos,
    mul_le_mul_of_nonneg_left g.layers (show 0 ≤ 6*K*t*l by positivity),
    mul_le_mul_of_nonneg_left g.margins (show 0 ≤ 2*A by positivity),
    mul_le_mul_of_nonneg_left g.openings (show 0 ≤ 6*B by positivity)]

end Slabs
end DrumProof.Barrier
