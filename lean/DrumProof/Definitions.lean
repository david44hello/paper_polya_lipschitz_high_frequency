-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open scoped ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def pd {d : ℕ} (i : Fin d) (u : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

def gradSq {d : ℕ} (u : E d → ℝ) (x : E d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2

def mass (u : E d → ℝ) : ℝ := ∫ x, (u x) ^ 2

def energy (u : E d → ℝ) : ℝ :=
  ∫ x, gradSq u x

def testFunctions (U : Set (E d)) : Submodule ℝ (E d → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩ =>
    ⟨ha.add hd, hb.add he, (tsupport_add _ _).trans (union_subset hc hf)⟩
  smul_mem' := fun c _ ⟨ha,hb,hc⟩ => ⟨contDiff_const.smul ha, hb.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hc⟩

def dirichletUpperBounds (U : Set (E d)) (k : ℕ) : Set ℝ :=
  {m : ℝ | ∃ V : Submodule ℝ (E d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

def eigenvalue (U : Set (E d)) (k : ℕ) := sInf (dirichletUpperBounds U k)

open Classical in
def count (U : Set (E d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k | eigenvalue U k ≤ E}

def vol (U : Set (E d)) : ℝ := (volume U).toReal

def weyl (d : ℕ) : ℝ := vol (Metric.ball (0 : E d) 1) / (2 * Real.pi) ^ d

def deficit (U : Set (E d)) (k : ℝ) : ℝ := weyl d * vol U * k ^ d - (count U (k ^ 2) : ℝ)

def Drum (U : Set (E d)) : Prop := IsOpen U ∧ U.Nonempty ∧ volume U ≠ ⊤

def Body (U : Set (E d)) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ Convex ℝ U

def inradius (U : Set (E d)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ x, Metric.ball x r ⊆ U}

open Classical in
def halfMean (U : Set (E d)) (w : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' n, Real.sqrt (w - eigenvalue U n)

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d : ℕ}

def surface (U : Set (E d)) : ℝ :=
  vol (Metric.ball (0 : E (d - 1)) 1) / 2 ^ (d-1) *
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) (frontier U)).toReal

def divField (X : E d → E d) (x : E d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ X x (EuclideanSpace.single i 1) i

def fluxes (U : Set (E d)) : Set ℝ :=
  {s | ∃ X : E d → E d, ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
    (∀ x, ‖X x‖ ≤ 1) ∧ s = ∫ x in U, divField X x}

def FinitePerimeter (U : Set (E d)) : Prop := BddAbove (fluxes U)
def perimeter (U : Set (E d)) : ℝ := sSup (fluxes U)

def crossFluxes (U : Set (E d)) (e : E d) : Set ℝ :=
  {s | ∃ X : E d → E d, ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
    (∀ x, ‖X x‖ ≤ 1 ∧ ⟪X x, e⟫_ℝ = 0) ∧ s = ∫ x in U, divField X x}

def crossArea (U : Set (E d)) (e : E d) : ℝ := sSup (crossFluxes U e)

def shift (U : Set (E d)) (q : E d) : Set (E d) := (fun x => x + q) '' U

def change (U : Set (E d)) (q : E d) : ℝ := vol (symmDiff U (shift U q))

def axial (U : Set (E d)) (e : E d) (h : ℝ) : ℝ :=
  sSup {s | ∃ t : ℝ, |t| ≤ h ∧ s = change U (t • e)}

def transverse (U : Set (E d)) (e : E d) (h : ℝ) : ℝ :=
  sSup {s | ∃ q : E d, ⟪q,e⟫_ℝ = 0 ∧ ‖q‖ ≤ h ∧ s = change U q}

def stretch (U : Set (E d)) (e : E d) (L : ℝ) : Set (E d) :=
  (fun x => x + ((L - 1) * ⟪x,e⟫_ℝ) • e) '' U

def LipschitzBoundary (U : Set (E d)) : Prop :=
  ∀ x ∈ frontier U, ∃ (e : E d) (r : ℝ) (f : E d → ℝ), ‖e‖ = 1 ∧ 0 < r ∧
    (∃ K, LipschitzWith K f) ∧ f 0 = 0 ∧ ∀ y ∈ Metric.ball x r,
      (y ∈ U ↔ f (y - x - ⟪y - x, e⟫_ℝ • e) < ⟪y - x, e⟫_ℝ)

def Stack (U : Set (E d)) (e : E d) (R : ℝ) : Prop :=
  Drum U ∧ ‖e‖ = 1 ∧
  (∀ x ∈ U, ⟪x,e⟫_ℝ ∈ Ioo (0 : ℝ) 1 ∧ ‖x - ⟪x,e⟫_ℝ • e‖ < R) ∧
  ∀ᵐ t : ℝ, Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = t}

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d : ℕ}

def ellipsoid (x : E d) (T : E d ≃ₗ[ℝ] E d) : Set (E d) :=
  (fun v => x + T v) '' Metric.closedBall 0 1

def MaxEllipsoid (U : Set (E d)) (x : E d) (T : E d ≃ₗ[ℝ] E d) : Prop :=
  ellipsoid x T ⊆ closure U ∧ ∀ y A, ellipsoid y A ⊆ closure U →
    vol (ellipsoid y A) ≤ vol (ellipsoid x T)

def convexGain (c : ℝ) (U : Set (E d)) (k : ℝ) :=
  c * vol U * k ^ d / (1 + k * inradius U)

def Eccentric (d : ℕ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ U : Set (E d), Body U →
    ∀ x T, MaxEllipsoid U x T → ∀ k : ℝ, 0 < k →
    ((d = 3 ∧ C ≤ Metric.diam U / inradius U) ∨
     C ≤ T.toLinearMap.singularValues 1 / T.toLinearMap.singularValues (d-1) ∨
     (C ≤ Metric.diam U / inradius U ∧ C ≤ k * inradius U)) →
    convexGain c U k ≤ deficit U k

def UniformSurface (d : ℕ) : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ U : Set (E d), Body U →
    ∀ k : ℝ, K ≤ k * inradius U → c * surface U * k ^ (d-1) ≤ deficit U k

def LipschitzSaving (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), IsOpen U → U.Nonempty →
    Bornology.IsBounded U → LipschitzBoundary U →
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, K ≤ k → c * surface U * k ^ (d-1) ≤ deficit U k

def HighVolume (d : ℕ) : Prop :=
  ∃ J c : ℝ, 0 < J ∧ 0 < c ∧ ∀ U : Set (E d), Body U →
    ∀ k : ℝ, 0 < k → J ≤ vol U * k ^ d → convexGain c U k ≤ deficit U k

def HighRank3 : Prop :=
  ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ U : Set (E 3), Body U → ∀ j : ℕ, j₀ ≤ j →
    ((j : ℝ) / (weyl 3 * vol U)) ^ ((2 : ℝ) / 3) < eigenvalue U (j-1)

def StrictPolya (U : Set (E d)) : Prop := ∀ k : ℝ, 0 < k → 0 < deficit U k

def LongThree : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Set (E 3), Body U →
    C ≤ Metric.diam U / inradius U → StrictPolya U

def FullSurface (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ U : Set (E d), Body U →
    ∀ k : ℝ, K ≤ Metric.diam U / inradius U → K ≤ k * inradius U →
    (weyl (d-1) / 4 - ε) * surface U * k ^ (d-1) ≤ deficit U k

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d : ℕ}

def DirectionalAt (d : ℕ) (c C : ℝ) : Prop :=
  ∀ U : Set (E d), IsOpen U → volume U ≠ ⊤ → ∀ e : E d, ‖e‖ = 1 →
    ∀ k : ℝ, 0 < k → k ^ d * (c * axial U e (1/k) - C * transverse U e (1/k)) ≤ deficit U k

def Directional (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ DirectionalAt d c C

def FiniteSaving (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), Drum U → FinitePerimeter U →
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, K ≤ k → c * perimeter U * k ^ (d-1) ≤ deficit U k

def AxisEstimate (U : Set (E d)) (e : E d) (c K : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ k : ℝ, K ≤ k →
    c * L * k ^ (d-1) * (crossArea U e + k * axial U e (1/(k*L))) ≤ deficit (stretch U e L) k

def AxisSaving (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 →
    BddAbove (crossFluxes U e) → ∃ K : ℝ, 0 < K ∧ AxisEstimate U e c K

def UniformAxes (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), Drum U → FinitePerimeter U →
    ∃ K : ℝ, 0 < K ∧ ∀ e : E d, ‖e‖ = 1 → AxisEstimate U e c K

def AnisotropicPlane : Prop :=
  ∀ U : Set (E 2), Drum U → FinitePerimeter U → ∃ R : ℝ, 0 < R ∧
    ∀ T : E 2 ≃ₗ[ℝ] E 2, R ≤ T.toLinearMap.singularValues 0 / T.toLinearMap.singularValues 1 →
      StrictPolya (T '' U)

def StackEstimate (U : Set (E d)) (e : E d) (c K : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ k : ℝ, K ≤ k →
    c * L * k ^ (d-1) * (1 + k * axial U e (1/(k*L))) ≤ deficit (stretch U e L) k

def UniformStacks (d : ℕ) : Prop :=
  ∀ R v : ℝ, 0 < R → 0 < v → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ U : Set (E d), ∀ e : E d, Stack U e R → v ≤ vol U → StackEstimate U e c K

def AllStretch (U : Set (E d)) (e : E d) : Prop :=
  ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → StrictPolya (stretch U e L)

def StackSaving (d : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ U : Set (E d), ∀ e : E d, Stack U e R →
    (∃ c K : ℝ, 0 < c ∧ 0 < K ∧ StackEstimate U e c K) ∧ (d = 3 → AllStretch U e)

end DrumProof

namespace DrumProof.Grid
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d : ℕ}

structure Frame (e : E d) where
  trans : E (d-1) →ₗᵢ[ℝ] E d
  orthogonal : ∀ y, ⟪trans y,e⟫_ℝ = 0
  onto : ∀ x, ⟪x,e⟫_ℝ = 0 → ∃ y, trans y = x

end DrumProof.Grid

namespace DrumProof.Grid.Frame
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Submodule
open scoped RealInnerProductSpace
variable {d : ℕ} {e : E d}

def point (f : Frame e) (z : ℝ × E (d-1)) : E d := z.1 • e + f.trans z.2

end DrumProof.Grid.Frame

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid
variable {d : ℕ}

def sectionAt (U : Set (E d)) {e : E d} (f : Frame e) (t : ℝ) : Set (E (d-1)) :=
  {y | f.point (t,y) ∈ U}

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

def JohnExistence (d : ℕ) : Prop := ∀ U : Set (E d), Body U → ∃ x T, MaxEllipsoid U x T

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d : ℕ}

def innerLayer (U : Set (E d)) (t : ℝ) : Set (E d) :=
  {x | ∃ r, t < r ∧ Metric.ball x r ⊆ U}

def DistanceCoarea (d : ℕ) : Prop :=
  ∀ U : Set (E d), Body U →
    vol U = ∫ t in Ioo 0 (inradius U), surface (innerLayer U t)

def SurfaceMono (d : ℕ) : Prop :=
  ∀ U V : Set (E d), Body U → Body V → U ⊆ V → surface U ≤ surface V

end DrumProof

namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

def LipschitzArea (d : ℕ) : Prop :=
  ∀ U : Set (E d), IsOpen U → U.Nonempty → Bornology.IsBounded U → LipschitzBoundary U →
    FinitePerimeter U ∧ perimeter U = surface U

end DrumProof

namespace DrumProof.LongSlab
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid Real Metric
variable {d m : ℕ} {e : E d}

def shadow (U : Set (E d)) (f : Frame e) := ⋃ x, sectionAt U f x

def ParallelCoarea (m : ℕ) : Prop :=
  ∀ S : Set (E m), Body S → ∀ r : ℝ, 0 < r →
    vol (thickening r S) - vol S = (∫ t in Ioo (0:ℝ) r, surface (thickening t S)) ∧
    vol S - vol (innerLayer S r) = ∫ t in Ioo (0:ℝ) r, surface (innerLayer S t)

end DrumProof.LongSlab

namespace DrumProof.LongSlab
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid Real Metric
variable {d m : ℕ} {e : E d}

def FrankLarsonHalf (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
    ∀ S : Set (E m), Body S → T ≤ inradius S →
      halfMean S 1 ≤ π * weyl (m+1) * vol S - (π * weyl m / 4 - ε) * surface S

end DrumProof.LongSlab

namespace DrumProof.LongSlab
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid Real Metric
variable {d m : ℕ} {e : E d}

def below (U : Set (E d)) (k : ℝ) :=
  {i : ℕ | eigenvalue U i < k^2}.ncard

def relative (U : Set (E d)) (k : ℝ) :=
  (below U k : ℝ) / (weyl d * vol U * k^d)

def orderTrace (q : ℕ) (S : Set (E m)) : ℝ :=
  if q = 1 then halfMean S 1 else
    ∑' i, (max (1-eigenvalue S i) 0) ^ ((q:ℝ)/2)

def orderWeyl (m q : ℕ) : ℝ :=
  if q = 1 then π*weyl (m+1) else
    Real.Gamma (1+(q:ℝ)/2) / ((4*π) ^ ((m:ℝ)/2) * Real.Gamma (1+(q:ℝ)/2+(m:ℝ)/2))

def HigherOrder : Prop :=
  ∀ m q : ℕ, 1 ≤ m → 2 ≤ q → ∀ S : Set (E m), Body S →
    orderTrace q S < orderWeyl m q * vol S

def LimitRatio (m q : ℕ) (b : ℝ) : Prop :=
  ∃ (Y : Set (E q)) (S : E q → Set (E m)), Body Y ∧
    (∀ y ∈ Y, Body (S y)) ∧ IntegrableOn (fun y => vol (S y)) Y ∧
    IntegrableOn (fun y => orderTrace q (S y)) Y ∧
    (∫ y in Y, orderTrace q (S y)) =
      b * (orderWeyl m q * ∫ y in Y, vol (S y))

def CollapseLimit (d : ℕ) : Prop :=
  ∀ (U : ℕ → Set (E d)) (x : ℕ → E d) (T : ℕ → E d ≃ₗ[ℝ] E d) (k : ℕ → ℝ),
    (∀ i, Body (U i)) → (∀ i, MaxEllipsoid (U i) (x i) (T i)) → (∀ i, 0 < k i) →
    ∀ a b : ℝ, 0 < a → (∀ i, a ≤ k i * inradius (U i)) →
    (∀ i, k i * inradius (U i) ≤ b) →
    Tendsto (fun i => vol (U i) * k i^d) atTop atTop →
    ∀ z : ℝ, Tendsto (fun i => relative (U i) (k i)) atTop (𝓝 z) →
    ∃ m : ℕ, 1 ≤ m ∧ m < d ∧ LimitRatio m (d-m) z ∧
      (m+1 = d → ∃ M : ℝ, ∃ᶠ i in atTop, k i * (T i).toLinearMap.singularValues 1 ≤ M)

end DrumProof.LongSlab

namespace DrumProof.Slice
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Real

def TangWang : Prop :=
  ∀ S : Set (E 2), IsOpen S → Bornology.IsBounded S → S.Nonempty →
    SimplyConnectedSpace S → ∀ p : ℝ, 0 < p →
      (count S (p^2) : ℝ) < vol S * p^2 / (4*π)

end DrumProof.Slice

namespace DrumProof.Grid.Frequency.Rough
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Metric
variable {m : ℕ}

def halfspace (x v : E m) := {y | ⟪y-x,v⟫_ℝ < 0}

structure SliceBounds (F : Set (E m)) (μ : Measure (E m)) (C : ℝ) : Prop where
  mixed (x : E m) (r : ℝ) (hr : 0 < r) :
    min (vol (ball x r ∩ F)) (vol (ball x r \ F)) ≤ C*r*μ.real (ball x r)
  shift (q : E m) : change F q ≤ ‖q‖*μ.real univ

end DrumProof.Grid.Frequency.Rough

namespace DrumProof.Grid.Frequency.Geom
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Rough Real Metric
open scoped symmDiff
variable {d m : ℕ} {e : E d}

def proj (e n : E d) := n - ⟪n,e⟫_ℝ • e

def weightAt (n : E d → E d) (e p : E d) := ‖proj e (n p)‖

def enlarged (U : Set (E d)) (p : E d) (k : ℝ) : Set (E d) :=
  {z | p + k⁻¹ • z ∈ U}

def planeError (U : Set (E d)) (p n : E d) (R k : ℝ) :=
  vol (ball (0 : E d) R ∩ (enlarged U p k ∆ Rough.halfspace 0 n))

def Tangent (U : Set (E d)) (p n : E d) :=
  ‖n‖ = 1 ∧ ∀ R : ℝ, 0 < R → Tendsto (planeError U p n R) atTop (𝓝 0)

def portion (ν : ℝ → Measure (E m)) (A : Set (ℝ × E m)) (x : ℝ) :=
  (ν x).real (Prod.mk x ⁻¹' A)

end DrumProof.Grid.Frequency.Geom

namespace DrumProof.Grid.Frequency.Geom
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Rough Real Metric
open scoped symmDiff
variable {d m : ℕ} {e : E d}

def pulled (p : E d) (k : ℝ) (A : Set (E d)) := {z | k • (z-p) ∈ A}
def scaledMass (μ : Measure (E d)) (p : E d) (k : ℝ) (A : Set (E d)) :=
  k^(d-1) * μ.real (pulled p k A)

end DrumProof.Grid.Frequency.Geom

namespace DrumProof.LongSlab
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid Real Metric
variable {d m : ℕ} {e : E d}

def slicedArea {d : ℕ} (U : Set (E d)) {e : E d} (f : Frame e) (x : ℝ) :=
  vol (Metric.ball (0 : E (d-1-1)) 1) / 2 ^ (d-1-1) *
    (Measure.hausdorffMeasure ((d-1-1 : ℕ) : ℝ) (sectionAt (frontier U) f x)).toReal

def BoundaryCoarea (d : ℕ) : Prop :=
  ∀ (U : Set (E d)), Body U → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
    Integrable (fun x => slicedArea U f x) ∧
    ∃ (μ : Measure (E d)) (a : E d → ℝ), IsFiniteMeasure μ ∧ Measurable a ∧
      (∀ᵐ x ∂μ, |a x| ≤ 1) ∧ μ.real univ = surface U ∧
      (∫ x, |a x| ∂μ) = 2 * vol (shadow U f) ∧
      (∫ x, Real.sqrt (1-(a x)^2) ∂μ) = ∫ x, slicedArea U f x

end DrumProof.LongSlab

namespace DrumProof.LongSlab
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Grid Real Metric
variable {d m : ℕ} {e : E d}

def JohnOuter (d : ℕ) : Prop :=
  ∀ U : Set (E d), Body U → ∀ x T, MaxEllipsoid U x T →
    ∀ y ∈ U, ‖T.symm (y-x)‖ ≤ (d:ℝ)

end DrumProof.LongSlab

namespace DrumProof.Grid.Frequency.BV
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Geom Rough
open scoped symmDiff
variable {d : ℕ}

def Test (O : Set (E d)) (X : E d → E d) :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ (∀ x, ‖X x‖ ≤ 1) ∧ tsupport X ⊆ O

def values (U O : Set (E d)) (P : E d → Prop) :=
  {s | ∃ X, Test O X ∧ (∀ x, P (X x)) ∧ s = ∫ x in U, divField X x}

def pairing (O : Set (E d)) (μ : Measure (E d)) (g : E d → E d) :=
  {s | ∃ X, Test O X ∧ s = ∫ p, ⟪X p,g p⟫_ℝ ∂μ}

def Duality (d : ℕ) : Prop :=
  ∀ (μ : Measure (E d)), IsFiniteMeasure μ → ∀ g : E d → E d, Measurable g →
    (∀ x, ‖g x‖ ≤ 1) → ∀ O : Set (E d), IsOpen O →
      IsLUB (pairing O μ g) (∫ x in O, ‖g x‖ ∂μ)

structure Transverse (U : Set (E d)) {e : E d} (f : Frame e) (C : ℝ)
    (ν : ℝ → Measure (E (d-1))) : Prop where
  finite (x : ℝ) : IsFiniteMeasure (ν x)
  bounded : ∀ᵐ x, SliceBounds (sectionAt U f x) (ν x) C
  tangent : ∀ᵐ x, ∀ᵐ y ∂ν x, ∃ v, Tangent (sectionAt U f x) y v
  slicing (O : Set (E d)) : IsOpen O →
    Integrable (Geom.portion ν (f.point ⁻¹' O)) ∧
      IsLUB (values U O (fun v => ⟪v,e⟫_ℝ = 0)) (∫ x, Geom.portion ν (f.point ⁻¹' O) x)

def Slicing (d : ℕ) (C : ℝ) : Prop :=
  ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 → BddAbove (crossFluxes U e) →
    ∀ f : Frame e, ∃ ν, Transverse U f C ν

structure Axial (U : Set (E d)) {e : E d} (f : Frame e) (σ : E (d-1) → Measure ℝ) :
    Prop where
  finite (y) : IsFiniteMeasure (σ y)
  mixed : ∀ᵐ y, ∀ I : Set ℝ, IsOpen I → Convex ℝ I →
    0 < volume (I ∩ {x | f.point (x,y) ∈ U}) →
    0 < volume (I \ {x | f.point (x,y) ∈ U}) → 1 ≤ (σ y).real I
  slicing (A : Set (E (d-1))) (I : Set ℝ) : IsOpen A → IsOpen I →
    IntegrableOn (fun y => (σ y).real I) A ∧
      IsLUB (values U (f.point '' (I ×ˢ A)) (fun v => ∃ c : ℝ, v = c • e))
        (∫ y in A, (σ y).real I)

def PlaneArea (μ : Measure (E d)) (p v : E d) :=
  ∃ f : Frame v, ∀ A : Set (E d), IsCompact A → ∀ a : ℝ,
    (Measure.map f.trans volume).real A < a →
      ∀ᶠ k : ℝ in atTop, scaledMass μ p k A < a

structure PerimeterData (U : Set (E d)) (μ : Measure (E d)) (n : E d → E d) : Prop where
  normal : Measurable n
  unit (x) : ‖n x‖ = 1
  tangent : ∀ᵐ p ∂μ, Tangent U p (n p) ∧ PlaneArea μ p (n p)
  polar (X : E d → E d) : ContDiff ℝ 1 X → HasCompactSupport X →
    (∫ x in U, divField X x) = ∫ p, ⟪X p,n p⟫_ℝ ∂μ
  lines (e : E d) (_he : ‖e‖ = 1) (f : Frame e) : ∃ σ, Axial U f σ

def PerimeterFacts (d : ℕ) :=
  ∀ U : Set (E d), Drum U → FinitePerimeter U →
    ∃ (μ : Measure (E d)) (n : E d → E d), IsFiniteMeasure μ ∧ PerimeterData U μ n

end DrumProof.Grid.Frequency.BV

namespace DrumProof.Whole
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
open Metric

def BoxSaving (d : ℕ) :=
  ∀ R v : ℝ, 0 < R → 0 < v → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ U : Set (E d), Drum U → v ≤ vol U → ∀ z, U ⊆ ball z R →
    ∀ e : E d, ‖e‖ = 1 → (∀ᵐ t : ℝ, Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = t}) →
    (∀ k : ℝ, K ≤ k → c*k^(d-1) ≤ deficit U k) ∧ (d = 3 → AllStretch U e)

end DrumProof.Whole
