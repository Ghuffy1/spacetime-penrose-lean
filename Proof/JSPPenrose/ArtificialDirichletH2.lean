module

public import JSPPenrose.ArtificialDirichletWeakSolution
public import EllipticPdes.Regularity.Local.InteriorH2Lip

/-!
The odd reflected solution of the artificial Dirichlet problem has local
second weak derivatives once its actual reflected operator is Lipschitz.
The upper forcing is an arbitrary L2 class. The estimate uses the L2
norms of the reflected source and value.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem odd_reflection_H2_of_H01
    (normal : SpatialIndex) {radius innerRadius : ℝ}
    (hinner : 0 < innerRadius) (hradii : innerRadius < radius)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ graph : H1amb (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal),
        graph ∈ H01 (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) →
        ∀ source : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal),
          (∀ test : SpatialPoint → ℝ,
            IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
              (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
                (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
                ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
                  source point * test point) →
          let region := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
          let hregion : MeasurableSet region :=
            isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
          ∃ extension : H1amb (ball (0 : SpatialPoint) radius),
            ∃ extendedSource : L2D (ball (0 : SpatialPoint) radius),
              IsLocalWeakSolution operator (ball (0 : SpatialPoint) radius) extension extendedSource ∧
              ((extension 0 : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
                  oddScalar normal (extendL2 hregion (graph 0))) ∧
              (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
                  oddGradient normal (fun index => extendL2 hregion (graph index.succ)) direction) ∧
              ((extendedSource : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
                  signedExtension normal (-1) (extendL2 hregion source)) ∧
              ∀ first second : SpatialIndex,
                ∃ derivative : L2D (closedBall (0 : SpatialPoint) innerRadius),
                  HasWeakDerivOn (closedBall (0 : SpatialPoint) innerRadius) first
                    (restrictL2 (Ω := closedBall (0 : SpatialPoint) innerRadius)
                      (extendL2 isOpen_ball.measurableSet (extension second.succ))) derivative ∧
                  ‖derivative‖ ≤ constant * (‖extendedSource‖ + ‖extension 0‖) := by
  obtain ⟨constant, hconstant, hestimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall (0 : SpatialPoint) innerRadius) (closedBall_subset_ball hradii)
  refine ⟨constant, hconstant, ?_⟩
  intro graph hgraph source hlocal
  obtain ⟨extension, extendedSource, hsolution, hvalue, hgradient, hsource⟩ :=
    odd_isLocalWeakSolution_of_H01 normal radius matrix operator hprincipal htransport hzeroth
      graph hgraph source hlocal
  exact ⟨extension, extendedSource, hsolution, hvalue, hgradient, hsource,
    hestimate extension extendedSource hsolution⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
