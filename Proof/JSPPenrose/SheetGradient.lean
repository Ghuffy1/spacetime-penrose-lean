import JSPPenrose.ReflectedAtlas

/-! The differential transports the intrinsic gradient and the metric norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

abbrev push (x : M) : SpatialTangent x →L[ℝ] SpatialTangent (R.map x) :=
  mfderiv (𝓡∂ 3) (𝓡∂ 3) R.map x

theorem push_surjective (x : M) : Function.Surjective (R.push x) := by
  let D : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M := ⟨R.map.toEquiv,R.smooth,R.smooth_inverse⟩
  exact (D.mfderivToContinuousLinearEquiv (by simp) x).surjective

theorem push_norm (x : M) (v : SpatialTangent x) :
    data.tangentNorm (R.map x) (R.push x v) = data.tangentNorm x v := by
  have w : data.tangentNorm (R.map x) (R.push x v) ^ 2 = data.tangentNorm x v ^ 2 := by
    rw [data.tangentNorm_sq,data.tangentNorm_sq]
    exact R.metric x v v
  exact (sq_eq_sq₀ (data.tangentNorm_nonneg _ _) (data.tangentNorm_nonneg _ _)).mp w

theorem gradient_pull (f : M → ℝ) (x : M)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f (R.map x)) :
    R.push x (data.gradient (f ∘ R.map) x) = data.gradient f (R.map x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v,rfl⟩ := R.push_surjective x w
  change data.metric.inner (R.map x) (R.push x (data.gradient (f ∘ R.map) x)) (R.push x v) =
    data.metric.inner (R.map x) (data.gradient f (R.map x)) (R.push x v)
  rw [R.metric,data.gradient_pairing,data.gradient_pairing,
    mvfderiv_comp x hf ((R.smooth x).mdifferentiableAt (by simp))]
  rfl

theorem gradient_odd (f : M → ℝ) (odd : ∀ x, f (R.map x) = -f x) (x : M)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f (R.map x)) :
    data.gradient f (R.map x) = -R.push x (data.gradient f x) := by
  have eq : f ∘ R.map = -f := funext odd
  rw [← R.gradient_pull f x hf,eq,← map_neg]
  congr 1
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  change data.metric.inner x (data.gradient (-f) x) v = data.metric.inner x (-data.gradient f x) v
  rw [map_neg]
  change _ = -data.metric.inner x (data.gradient f x) v
  rw [data.gradient_pairing,data.gradient_pairing,mvfderiv_neg]
  rfl

end JSPPenrose.FixedProfileJet.SheetReflection
