/-
Adapted for functions of bounded variation from EllipticPdes.Analysis.
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under the Apache 2.0 license. See third_party/elliptic-pde/LICENSE.
Modifications for the spacetime Penrose verification.
-/
import JSPPenrose.CutTransition
import EllipticPdes.Analysis.FrechetKolmogorov

/-! A cube estimate for square-root translation moduli in dimension three. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts.Euclidean
open EllipticPdes.Analysis EllipticPdes.Analysis.FrechetKolmogorov
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L" => EucL2 3
variable {f : V → ℝ} {A R M : ℝ} {S : Set L}


theorem compact (ha : 0 ≤ A) (hbdd : ∀ g ∈ S, ‖g‖ ≤ M)
    (hsupp : ∀ g ∈ S, ∀ᵐ x ∂volume, x ∉ closedBall (0 : V) R → g x = 0)
    (hmod : ∀ g ∈ S, ∀ h, ‖transL2 h g - g‖ ^ 2 ≤ A * ‖h‖) :
    TotallyBounded S := by
  apply totallyBounded_of_approx
  intro ε hε
  have ht : Tendsto (fun r : ℝ => 8 * (A * (2 * r))) (𝓝[>] 0) (𝓝 0) := by
    have ht₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((ht₀.const_mul 2).const_mul A).const_mul 8
  obtain ⟨η,hη,hlt⟩ := ((eventually_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  change 0 < η at hη
  let K : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(⌈R / η⌉ + 1)) (⌈R / η⌉ + 1))
  have happrox : ∀ g ∈ S, ‖g - avg η K g‖ < ε := by
    intro g hg
    have hs : ∀ᵐ x ∂volume, x ∉ (⋃ k ∈ K, cube η k) → g x = 0 := by
      filter_upwards [hsupp g hg] with x hx
      exact fun hn => hx (fun hb => hn (closedBall_subset_iUnion_cube hη R hb))
    have hpt : ∀ w ∈ dbox η, ‖transL2 w g - g‖ ^ 2 ≤ A * (2 * η) := by
      intro w hw
      refine (hmod g hg w).trans (mul_le_mul_of_nonneg_left ?_ ha)
      have hy : ‖w‖ ^ 2 ≤ (3:ℝ) * η ^ 2 := by
        simpa using normSq_le_of_mem_dbox hw
      nlinarith [norm_nonneg w]
    have hi : (∫ w in dbox η, ‖transL2 w g - g‖ ^ 2) ≤
        (2 * η) ^ 3 * (A * (2 * η)) := by
      refine (setIntegral_mono_on (integrableOn_dbox_translation_modulus g)
        (integrableOn_const (volume_dbox_ne_top η)) (measurableSet_dbox η) hpt).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, volume_real_dbox hη.le]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    refine lt_of_le_of_lt ((norm_sq_sub_avg_le_translation hη hs).trans
      (mul_le_mul_of_nonneg_left hi (by positivity))) ?_
    convert hlt using 1
    field_simp
    ring
  refine ⟨avg η K '' S, ?_, ?_⟩
  · have : FiniteDimensional ℝ (Submodule.span ℝ (cubeIndicator η '' (K : Set (Fin 3 → ℤ)))) :=
      FiniteDimensional.span_of_finite ℝ (K.finite_toSet.image _)
    refine totallyBounded_of_finiteDimensional_bounded
      (Submodule.span ℝ (cubeIndicator η '' (K : Set (Fin 3 → ℤ)))) ?_ ?_
    · rintro _ ⟨g, _, rfl⟩; exact avg_mem_span η K g
    · apply (Metric.isBounded_closedBall (x := (0 : EucL2 3)) (r := M + ε)).subset
      rintro _ ⟨g, hg, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖avg η K g‖ ≤ ‖g‖ + ‖g - avg η K g‖ :=
        calc ‖avg η K g‖ = ‖g - (g - avg η K g)‖ := by congr 1; abel
          _ ≤ ‖g‖ + ‖g - avg η K g‖ := norm_sub_le _ _
      linarith [hbdd g hg, (happrox g hg).le]
  · intro g hg
    refine ⟨avg η K g, ⟨g, hg, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact happrox g hg


end Robinson.Cuts.Euclidean
end JSPPenrose.FixedProfileJet.ExhaustionData
