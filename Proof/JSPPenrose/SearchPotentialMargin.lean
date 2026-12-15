import JSPPenrose.OpenSurfacePair
import JSPPenrose.SearchStability

/-! The search energy margin is a lower bound for the gap between Gauss curvature and the stability potential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open TopologicalSpace EmbeddedSurface
variable {X : Y.UnitNormalField data} {U : Opens S} {z : U}
set_option maxHeartbeats 400000

theorem stability_margin (surface : EmbeddedSurface M S) (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) (h : μ ≤ constraintMargin data (surface.map point)) :
    normal.stabilityPotential sign point + μ ≤ surface.gaussCurvature data point := by
  apply le_sub_iff_add_le.mp
  apply normal.stabilityPotential_le_gauss_sub_of_null_energy_margin sign μ point
  unfold constraintMargin at h
  have hunit : data.tangentNorm (surface.map point) (normal.value point) = 1 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hnorm := (normal.isUnitNormal point).1
    change inner ℝ (normal.value point) (normal.value point) = 1 at hnorm
    rw [real_inner_self_eq_norm_sq] at hnorm
    rw [data.tangentNorm_eq_bundle_norm]
    nlinarith [norm_nonneg (normal.value point)]
  have habsolute := data.abs_momentumCovector_apply_le (surface.map point) (normal.value point)
  rw [hunit, mul_one] at habsolute
  cases sign <;> simp only [HorizonSign.factor, one_mul, neg_one_mul] <;>
    have hleft := (abs_le.mp habsolute).1 <;>
    have hright := (abs_le.mp habsolute).2 <;> linarith

variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
    [PreconnectedSpace S]

theorem SearchFace.lapse_at_margin (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    ∃ f g : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ z, 0 < f z) ∧ (∀ z, 0 < g z) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
        μ * logLapseInterpolation f g t z ≤
          Y.surfaceDriftOperator data (Y.gaussCurvature data)
            (t • (unshift N).signedStabilityDrift σ) (logLapseInterpolation f g t) z := by
  obtain ⟨eig,heig,u,hu,hp,he⟩ := h.stability hs
  have hgap (z : S) := stability_margin Y N .future z
    (hs.shifted _ (interior_subset
      (hs.free ((supportRegion_closed _ _ _ _).frontier_subset (h.frontier z)))))
  obtain ⟨f,g,_,_,hf,hg,hfp,hgp,_,_,_,_,_,_,hl⟩ :=
    Y.exists_uniform_positive_log_lapse_of_stable_lower_potential (data.traceShift σ k)
      _ _ (N.stabilityPotential_smooth .future) (fun y => Y.gaussCurvature_smooth _ y)
      _ (N.signedStabilityDrift_smooth .future) μ hs.margin hgap u hu hp
      (fun y => (mul_nonneg heig (hp y).le).trans_eq (he y).symm)
  rw [unshift_drift N] at hl
  exact ⟨f,g,hf,hg,hfp,hgp,fun t ht => hl t ht.1 ht.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
