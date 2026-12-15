import JSPPenrose.ReflectedAtlas

/-! The reflected capillary equation in matching coordinates, including the sign of every Hessian term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open CoupledWarp ChartComparison

theorem mirror_gradient {g G : TensorField} {x : SpatialPoint}
    (h : g x = G x) (f : SpatialPoint → ℝ) :
    coordinateGradient g (fun y => -f y) x = -coordinateGradient G f x := by
  funext i
  simp only [coordinateGradient,h,partialDerivative_neg,mul_neg,Finset.sum_neg_distrib,Pi.neg_apply]

theorem mirror_pairing {g G : TensorField} {x : SpatialPoint}
    (h : g x = G x) (f : SpatialPoint → ℝ) :
    WarpedGraph.gradientPairing g (fun y => -f y) (fun y => -f y) x =
      WarpedGraph.gradientPairing G f f x := by
  simp only [WarpedGraph.gradientPairing,partialDerivative_neg,mirror_gradient h,
    Pi.neg_apply,neg_mul_neg]

theorem mirror_hessian {g G : TensorField} {x : SpatialPoint}
    (hg : g =ᶠ[𝓝 x] G) (f : SpatialPoint → ℝ) :
    coordinateHessian g (fun y => -f y) x = -coordinateHessian G f x := by
  have d (i : SpatialIndex) : partialDerivative i (fun y => -f y) =
      fun y => -partialDerivative i f y := funext (partialDerivative_neg i f)
  ext i j
  simp only [coordinateHessian,d,partialDerivative_neg,coordinateChristoffel_congr hg,
    mul_neg,Finset.sum_neg_distrib,Matrix.neg_apply]
  ring

theorem mirror_principal {g G : TensorField} {x : SpatialPoint}
    (hg : g x = G x) (l : ℝ → ℝ) (h f : SpatialPoint → ℝ) :
    coordinateCoupledPrincipal g l h (fun y => -f y) x =
      coordinateCoupledPrincipal G l h f x := by
  ext i j
  simp only [coordinateCoupledPrincipal,coordinateFluxWeight,mirror_pairing hg,
    mirror_gradient hg,hg,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Pi.neg_apply,neg_mul_neg]

theorem mirror_trace {g G K T : TensorField} {x : SpatialPoint}
    (hg : g =ᶠ[𝓝 x] G) (hk : T x = -K x) (l : ℝ → ℝ) (h f : SpatialPoint → ℝ) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, coordinateCoupledPrincipal g l h (fun y => -f y) x i j *
      (K x i j + coordinateFluxWeight g l h (fun y => -f y) x *
        coordinateHessian g (fun y => -f y) x i j)) =
    -(∑ i : SpatialIndex, ∑ j : SpatialIndex, coordinateCoupledPrincipal G l h f x i j *
      (T x i j + coordinateFluxWeight G l h f x * coordinateHessian G f x i j)) := by
  simp only [mirror_principal hg.eq_of_nhds,mirror_hessian hg,coordinateFluxWeight,
    mirror_pairing hg.eq_of_nhds,hk,Matrix.neg_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end JSPPenrose.FixedProfileJet.SheetReflection
