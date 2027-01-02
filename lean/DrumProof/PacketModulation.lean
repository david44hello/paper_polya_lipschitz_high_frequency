-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketSeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real
open scoped ContDiff

variable {m : ℕ} {u : E m → ℝ} {S : Set (E m)}

def phase (p : ℝ) (j : Fin m) : E m →L[ℝ] ℝ := p • EuclideanSpace.proj j

def cosine (p : ℝ) (j : Fin m) (u : E m → ℝ) (x : E m) := cos (phase p j x) * u x
def sine (p : ℝ) (j : Fin m) (u : E m → ℝ) (x : E m) := sin (phase p j x) * u x

theorem cos_test (hu : u ∈ testFunctions S) (p : ℝ) (j : Fin m) :
    cosine p j u ∈ testFunctions S :=
  ⟨((phase p j).contDiff.cos).mul hu.1,hu.2.1.mul_left,
    tsupport_mul_subset_right.trans hu.2.2⟩

theorem sin_test (hu : u ∈ testFunctions S) (p : ℝ) (j : Fin m) :
    sine p j u ∈ testFunctions S :=
  ⟨((phase p j).contDiff.sin).mul hu.1,hu.2.1.mul_left,
    tsupport_mul_subset_right.trans hu.2.2⟩

theorem pd_cos (hu : u ∈ testFunctions S) (p : ℝ) (j i : Fin m) :
    pd i (cosine p j u) = cosine p j (pd i u) - (if i = j then p else 0) • sine p j u := by
  funext x
  have h := (phase p j).hasFDerivAt.cos.fun_mul
    ((hu.1.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
  have he : phase p j (EuclideanSpace.single i 1) = if i = j then p else 0 := by
    by_cases hij : i = j
    · simp [phase,hij]
    simp [phase,hij,Ne.symm hij]
  unfold pd cosine sine
  rw [h.fderiv]
  simp only [add_apply,smul_apply,Pi.sub_apply,
    Pi.smul_apply,he,smul_eq_mul]
  ring

theorem pd_sin (hu : u ∈ testFunctions S) (p : ℝ) (j i : Fin m) :
    pd i (sine p j u) = sine p j (pd i u) + (if i = j then p else 0) • cosine p j u := by
  funext x
  have h := (phase p j).hasFDerivAt.sin.fun_mul
    ((hu.1.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
  have he : phase p j (EuclideanSpace.single i 1) = if i = j then p else 0 := by
    by_cases hij : i = j
    · simp [phase,hij]
    simp [phase,hij,Ne.symm hij]
  unfold pd cosine sine
  rw [h.fderiv]
  simp only [add_apply,smul_apply,Pi.add_apply,
    Pi.smul_apply,he,smul_eq_mul]
  ring

theorem pd_add {v : E m → ℝ} (hu : u ∈ testFunctions S) (hv : v ∈ testFunctions S)
    (a : ℝ) (i : Fin m) : pd i (u+a • v) = pd i u + a • pd i v := by
  funext x
  have hx := (hu.1.differentiable (by simp)) x
  have hy := (hv.1.differentiable (by simp)) x
  unfold pd
  rw [fderiv_add hx (hy.const_smul a),fderiv_const_smul hy]
  rfl

theorem lap_cos (hu : u ∈ testFunctions S) (p : ℝ) (j : Fin m) (x : E m) :
    lap (cosine p j u) x = cos (phase p j x) * lap u x -
      2*p*sin (phase p j x)*pd j u x - p^2*cosine p j u x := by
  have h (i : Fin m) :
      pd i (pd i (cosine p j u)) x =
        cos (phase p j x) * pd i (pd i u) x -
          if i = j then 2*p*sin (phase p j x)*pd j u x + p^2*cosine p j u x else 0 := by
    rw [pd_cos hu,sub_eq_add_neg,← neg_smul,
      pd_add (cos_test (partial_test hu i) p j) (sin_test hu p j),
      pd_cos (partial_test hu i),pd_sin hu]
    by_cases hij : i = j <;> simp only [hij,ite_false,ite_true,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,cosine,sine] <;> ring
  unfold lap
  simp only [Finset.sum_apply,h,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

theorem lap_sin (hu : u ∈ testFunctions S) (p : ℝ) (j : Fin m) (x : E m) :
    lap (sine p j u) x = sin (phase p j x) * lap u x +
      2*p*cos (phase p j x)*pd j u x - p^2*sine p j u x := by
  have h (i : Fin m) :
      pd i (pd i (sine p j u)) x =
        sin (phase p j x) * pd i (pd i u) x +
          if i = j then 2*p*cos (phase p j x)*pd j u x - p^2*sine p j u x else 0 := by
    rw [pd_sin hu,pd_add (sin_test (partial_test hu i) p j) (cos_test hu p j),
      pd_sin (partial_test hu i),pd_cos hu]
    by_cases hij : i = j <;> simp only [hij,ite_false,ite_true,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,cosine,sine] <;> ring
  unfold lap
  simp only [Finset.sum_apply,h,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

def errorFn (q : ℝ) (u : E m → ℝ) (x : E m) := q^2*u x - packetFn u x

theorem pair_error (hu : u ∈ testFunctions S) {p q : ℝ} (hp : p^2+q^2 = 1)
    (j : Fin m) (x : E m) :
    errorFn q (cosine p j u) x ^ 2 + errorFn q (sine p j u) x ^ 2 =
      lap u x ^ 2 + 4*p^2*pd j u x ^ 2 := by
  unfold errorFn packetFn
  rw [Pi.add_apply,Pi.add_apply,lap_cos hu,lap_sin hu,show q^2 = 1-p^2 by linarith]
  unfold cosine sine
  linear_combination (lap u x ^ 2 + 4*p^2*pd j u x ^ 2) * sin_sq_add_cos_sq (phase p j x)

theorem test_sq_integrable (hu : u ∈ testFunctions S) : Integrable (fun x => u x ^ 2) :=
  (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hu.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num))

theorem error_test (hu : u ∈ testFunctions S) (q : ℝ) : errorFn q u ∈ testFunctions S :=
  (testFunctions S).sub_mem ((testFunctions S).smul_mem (q^2) hu) (packet_test hu)

theorem lap_test (hu : u ∈ testFunctions S) : lap u ∈ testFunctions S :=
  (testFunctions S).sum_mem fun i _ => partial_test (partial_test hu i) i

theorem residual_mass (hu : u ∈ testFunctions S) (q : ℝ) :
    ‖q^2 • testLp hu - testLp (packet_test hu)‖^2 = mass (errorFn q u) := by
  apply output_sq
  filter_upwards [Lp.coeFn_sub (q^2 • testLp hu) (testLp (packet_test hu)),
    Lp.coeFn_smul (q^2) (testLp hu),testLp_ae hu,testLp_ae (packet_test hu)] with x h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄]
  rfl

theorem mod_mass (hu : u ∈ testFunctions S) (p : ℝ) (j : Fin m) :
    mass (cosine p j u) + mass (sine p j u) = mass u := by
  unfold mass
  rw [← integral_add (test_sq_integrable (cos_test hu p j)) (test_sq_integrable (sin_test hu p j))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    unfold cosine sine
    linear_combination (u x)^2 * sin_sq_add_cos_sq (phase p j x)

theorem mod_error (hu : u ∈ testFunctions S) {p q : ℝ} (hp : p^2+q^2 = 1) (j : Fin m) :
    mass (errorFn q (cosine p j u)) + mass (errorFn q (sine p j u)) =
      mass (lap u) + 4*p^2*mass (pd j u) := by
  unfold mass
  rw [← integral_add (test_sq_integrable (error_test (cos_test hu p j) q))
    (test_sq_integrable (error_test (sin_test hu p j) q)),← integral_const_mul,
    ← integral_add (test_sq_integrable (lap_test hu))
      ((test_sq_integrable (partial_test hu j)).const_mul (4*p^2))]
  exact integral_congr_ae (Filter.Eventually.of_forall (pair_error hu hp j))

theorem seed_of_pair (hu : u ∈ testFunctions S) {p q s : ℝ} (hp : p^2+q^2 = 1)
    (hq : 0 < q) (hs : 0 < s) (j : Fin m)
    (he : (1+s)^2*(mass (lap u)+4*p^2*mass (pd j u)) < (s*q^2)^2*mass u) :
    ∃ C, Nonempty (Seed S q s C) := by
  have chooseOne {v : E m → ℝ} (hv : v ∈ testFunctions S)
      (h : (1+s)^2 * mass (errorFn q v) < (s*q^2)^2 * mass v) :
      ∃ C, Nonempty (Seed S q s C) := by
    have hm : ‖testLp hv‖^2 = mass v := output_sq (testLp_ae hv)
    rw [← residual_mass hv,← hm,← mul_pow,← mul_pow] at h
    have hl := lt_of_pow_lt_pow_left₀ 2 (by positivity) h
    have hn : 0 < ‖testLp hv‖ := by
      by_contra! h'
      exact hl.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h').trans
        (mul_nonneg (by positivity) (norm_nonneg _)))
    exact seed_of_residual hv hs hq hn hl.le
  rw [← mod_error hu hp j,← mod_mass hu p j] at he
  by_cases h : (1+s)^2 * mass (errorFn q (cosine p j u)) < (s*q^2)^2*mass (cosine p j u)
  · exact chooseOne (cos_test hu p j) h
  exact chooseOne (sin_test hu p j) (by linarith only [h,he])

end DrumProof.Grid.Frequency
