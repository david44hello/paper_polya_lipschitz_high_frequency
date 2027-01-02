-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelDet
public import DrumProof.Channel
public import DrumProof.Junction

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- Changing the metric along a single scalar channel changes the phase by at most π/2. -/
theorem phase_single_rank [FiniteDimensional ℝ X] (A B : MetricForm X)
    {K : LinearMap.BilinForm ℝ X} (hk : K.IsSymm) {u : X →ₗ[ℝ] ℝ} {ε : ℝ}
    (hB : ∀ x y, B.form x y = A.form x y - ε * u x * u y) :
    |B.phase hk - A.phase hk| ≤ Real.pi/2 := by
  have bound (P Q : MetricForm X)
      (h : ∀ x y, u x = u y → diag P.form x - diag Q.form x = diag P.form y - diag Q.form y) :
      P.phase hk - Q.phase hk ≤ Real.pi/2 := by
    rw [sub_le_iff_le_add']
    simpa only [MetricForm.phase, Module.finrank_self, Nat.cast_one, mul_one] using
      (Q.pencil hk).phi_bound (P.pencil hk) LinearMap.id (fun _ => rfl) u h (by simp [diag])
  have hD (x y : X) (h : u x = u y) :
      diag A.form x - diag B.form x = diag A.form y - diag B.form y := by
    simp only [diag, hB, sub_sub_cancel, h]
  refine abs_sub_le_iff.mpr ⟨bound B A ?_, bound A B hD⟩
  intro x y h
  rw [← neg_sub, hD x y h, neg_sub]

end DrumProof.Phase.Channel
