import JSPPenrose.SurfaceInteriorH2
import JSPPenrose.SurfaceWeakH2Holder

/-!
Actual two-dimensional weak principal solutions have uniformly bounded
Holder representatives on smaller coordinate balls.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem eLpNorm_restrict_eq_coe_norm (region : Set SurfacePoint) (value : EucL2 2) :
    eLpNorm (value : SurfacePoint → ℝ) 2 (volume.restrict region) =
      ENNReal.ofReal ‖restrictL2 (Ω := region) value‖ := by
  rw [← eLpNorm_congr_ae (coeFn_restrictL2 (Ω := region) value)]
  simpa only [ofReal_norm] using (Lp.eNorm_def (restrictL2 (Ω := region) value)).symm

theorem eLpNorm_restrict_le_norm (region : Set SurfacePoint) (value : EucL2 2) :
    eLpNorm (value : SurfacePoint → ℝ) 2 (volume.restrict region) ≤ ENNReal.ofReal ‖value‖ := by
  rw [eLpNorm_restrict_eq_coe_norm]
  exact ENNReal.ofReal_le_ofReal (norm_restrictL2_le value)

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space M] [T2Space S] in
theorem exists_surface_local_holder_estimate (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (base : SurfacePoint)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (htarget : closedBall base outerRadius ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ (constant : ℝ) (_ : 0 ≤ constant) (holder : ℝ≥0),
      ∀ (function : EucL2 2) (derivative : Fin 2 → EucL2 2),
        HasWeakGradOn (ball base outerRadius) function (fun i => derivative i) →
        ∀ (source : SurfacePoint → ℝ) (hsource : MemLp source 2 (volume.restrict (ball base outerRadius))),
          LocalWeakSol (ball base outerRadius)
            (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center))
            (fun _ _ => 0) (fun _ => 0) source function (fun i => derivative i) →
          ∀ bound : ℝ≥0, ‖function‖ ≤ bound → (∀ i, ‖derivative i‖ ≤ bound) →
            ‖hsource.toLp source‖ ≤ bound →
            ∃ representative : SurfacePoint → ℝ,
              representative =ᵐ[volume.restrict (ball base radius)] function ∧
              HolderOnWith (holder * bound) (1 / 2 : ℝ≥0) representative (closedBall base radius) ∧
              ∀ point ∈ closedBall base radius, ‖representative point‖ ≤ constant * bound := by
  let middle := (radius + outerRadius) / 2
  have hmiddlePositive : 0 < middle := by dsimp [middle]; linarith
  have hinner : radius < middle := by dsimp [middle]; linarith
  have houter : middle < outerRadius := by dsimp [middle]; linarith
  obtain ⟨hessianConstant, hhessianNonneg, hhessian⟩ :=
    surface.exists_surface_interior_H2_estimate data center base outerRadius (hradius.trans hradii)
      htarget (closedBall base middle) (isCompact_closedBall base middle) (closedBall_subset_ball houter)
  obtain ⟨supConstant, hsupNonneg, holderConstant, hholder⟩ :=
    SurfaceCalculus.exists_uniform_bounded_holder_representative_of_weakH2 base hradius hinner
  let factor : ℝ≥0 := ⟨max 1 (2 * hessianConstant), le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨supConstant * factor, mul_nonneg hsupNonneg factor.coe_nonneg,
    holderConstant * factor, ?_⟩
  intro function derivative hweak source hsource hsolution bound hfunctionBound hderivativeBound hsourceBound
  have hessians : ∀ i j : Fin 2, ∃ value : L2D (closedBall base middle),
      HasWeakDerivOn (closedBall base middle) j (restrictL2 (derivative i)) value ∧
      ‖value‖ ≤ factor * bound := by
    intro i j
    obtain ⟨value, hvalue, hnorm⟩ := hhessian function derivative hweak source hsource hsolution j i
    refine ⟨value, hvalue, hnorm.trans ?_⟩
    have hvalueBound : ‖restrictL2 (Ω := ball base outerRadius) function‖ ≤ bound :=
      (norm_restrictL2_le function).trans hfunctionBound
    have hfactor : 2 * hessianConstant ≤ (factor : ℝ) := le_max_right _ _
    calc
      hessianConstant * (‖hsource.toLp source‖ + ‖restrictL2 (Ω := ball base outerRadius) function‖)
          ≤ hessianConstant * (2 * (bound : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hhessianNonneg
      _ ≤ factor * bound := by nlinarith [bound.coe_nonneg]
  choose second hsecond hsecondBound using hessians
  have hsecondWeak (i : Fin 2) : HasWeakGradOn (ball base middle)
      (derivative i) (fun j => second i j) :=
    (SurfaceCalculus.surface_hasWeakGradOn_of_second_derivatives isClosed_closedBall.measurableSet
      (derivative i) (second i) (hsecond i)).mono ball_subset_closedBall
  have hsecondMem (i j : Fin 2) : MemLp (second i j : SurfacePoint → ℝ) 2
      (volume.restrict (ball base middle)) :=
    (Lp.memLp (second i j)).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hsecondNorm (i j : Fin 2) : eLpNorm (second i j : SurfacePoint → ℝ) 2
      (volume.restrict (ball base middle)) ≤ ((factor * bound : ℝ≥0) : ℝ≥0∞) := by
    apply (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
    rw [← Lp.eNorm_def]
    exact_mod_cast hsecondBound i j
  have hone : 1 ≤ (factor : ℝ) := le_max_left _ _
  have hfactorBound : ENNReal.ofReal (bound : ℝ) ≤ ((factor * bound : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_mul_of_one_le_left bound.coe_nonneg hone)
  obtain ⟨representative, hrepresentative, hregular, hsup⟩ :=
    hholder function (fun i => derivative i) (fun i j => second i j)
      (hweak.mono (ball_subset_ball houter.le)) hsecondWeak
      ((Lp.memLp function).mono_measure Measure.restrict_le_self)
      (fun i => (Lp.memLp (derivative i)).mono_measure Measure.restrict_le_self)
      hsecondMem (factor * bound)
      ((SurfaceCalculus.eLpNorm_restrict_le_norm (ball base middle) function).trans
        ((ENNReal.ofReal_le_ofReal hfunctionBound).trans hfactorBound))
      (fun i => (SurfaceCalculus.eLpNorm_restrict_le_norm (ball base middle) (derivative i)).trans
        ((ENNReal.ofReal_le_ofReal (hderivativeBound i)).trans hfactorBound))
      hsecondNorm
  refine ⟨representative, hrepresentative, ?_, ?_⟩
  · simpa only [mul_assoc] using hregular
  · intro point hpoint
    simpa only [NNReal.coe_mul, mul_assoc] using hsup point hpoint

end

end JSPPenrose.EmbeddedSurface
