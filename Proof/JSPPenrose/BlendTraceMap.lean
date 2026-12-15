import JSPPenrose.BlendTraceBound
import JSPPenrose.SmoothInitialDataPullback

/-! A pointwise isometry identifying the second tensors preserves their traces, including at boundary points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open SmoothInitialData CollarConstraint FiberBundle
open scoped Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (F G : SmoothInitialData M) {K : Set M} {time : M → ℝ}


variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {p : M} {q : N}

theorem trace_in_basis (p : M) (e : Module.Basis SpatialIndex ℝ (SpatialTangent p)) :
    traceValue F p = ∑ i, ∑ j,
      ((Matrix.of fun a b => F.metric.inner p (e a) (e b)) : CovariantTensor)⁻¹ i j *
        F.secondFundamentalForm p (e i) (e j) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨F.metric.toRiemannianMetric⟩
  exact MetricContraction.trace_eq_inverse_gram e (F.secondFundamentalForm p)

theorem trace_identification (D : SmoothInitialData N)
    (L : SpatialTangent p →ₗ[ℝ] SpatialTangent q)
    (hg : ∀ v w, F.metric.inner p v w = D.metric.inner q (L v) (L w))
    (ht : ∀ v w, F.secondFundamentalForm p v w = D.secondFundamentalForm q (L v) (L w)) :
    traceValue F p = traceValue D q := by
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hp := F.metric.pos p v hne
    rw [hg,hv,map_zero] at hp
    exact lt_irrefl _ hp
  have hdim : Module.finrank ℝ (SpatialTangent p) = Module.finrank ℝ (SpatialTangent q) := rfl
  let I := LinearEquiv.ofBijective L
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let e : Module.Basis SpatialIndex ℝ (SpatialTangent p) :=
    (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  rw [trace_in_basis F p e,trace_in_basis D q (e.map I)]
  simp_rw [hg,ht,Module.Basis.map_apply]
  rfl

theorem trace_local (p : M)
    (hg : F.metric.inner p = G.metric.inner p) (ht : F.secondFundamentalForm p =
      G.secondFundamentalForm p) : traceValue F p = traceValue G p :=
  trace_identification F G (LinearMap.id : SpatialTangent p →ₗ[ℝ] SpatialTangent p)
    (fun v w => by rw [hg]; rfl) (fun v w => by rw [ht]; rfl)

theorem trace_pullback (D : SmoothInitialData N) (f : M → N) (p : M)
    (hg : F.metric.inner p = SmoothMetricPullback.form D.metric f p)
    (ht : F.secondFundamentalForm p = SmoothMetricPullback.tensor D.secondFundamentalForm f p) :
    traceValue F p = traceValue D (f p) :=
  trace_identification F D (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p).toLinearMap
    (fun v w => by rw [hg]; rfl) (fun v w => by rw [ht]; rfl)

end JSPPenrose.FixedProfileJet.ExhaustionData
