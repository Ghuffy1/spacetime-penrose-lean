module

public import JSPPenrose.ArtificialDirichletInnerEquation

/-!
An inner-half-ball equation may be stated using the representatives of
the original outer H01 graph. Canonical L2 restriction gives the graph
used by the inner odd-reflection theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem odd_inner_isLocalWeakSolution_of_variational
    (normal : SpatialIndex) {outerRadius radius : ℝ} (hradii : radius ≤ outerRadius)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (graph : H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (source : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
          ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal, source point * test point) :
    let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
    let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    let restricted := restrictHalfBallGraph normal outerRadius radius graph
    ∃ extension : H1amb (ball (0 : SpatialPoint) radius),
      ∃ extendedSource : L2D (ball (0 : SpatialPoint) radius),
        IsLocalWeakSolution operator (ball (0 : SpatialPoint) radius) extension extendedSource ∧
        ((extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          oddScalar normal (extendL2 hinner (restricted 0))) ∧
        (∀ direction, (extension direction.succ : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
            oddGradient normal (fun index => extendL2 hinner (restricted index.succ)) direction) ∧
        ((extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension normal (-1) (extendL2 hinner source)) := by
  let outer := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal
  let inner := ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal
  let houter : MeasurableSet outer := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let hinner : MeasurableSet inner := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let restricted := restrictHalfBallGraph normal outerRadius radius graph
  have hcomponent (index : Fin 4) : (restricted index : SpatialPoint → ℝ) =ᵐ[volume.restrict inner]
      (graph index : SpatialPoint → ℝ) :=
    coeFn_restrictL2_extendL2_of_subset houter hinner
      (inter_subset_inter_left _ (ball_subset_ball hradii)) (graph index)
  apply odd_inner_isLocalWeakSolution_of_outer_H01 normal hradii matrix operator hprincipal htransport hzeroth
    graph hgraph source
  dsimp only
  intro test htest
  calc
    _ = ∑ column, ∫ point in inner,
        (∑ row, matrix point row column * graph row.succ point) * partialD column test point := by
      apply Finset.sum_congr rfl
      intro column _
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun row : SpatialIndex => hcomponent row.succ)] with point hpoint
      congr 1
      apply Finset.sum_congr rfl
      intro row _
      rw [hpoint row]
    _ = _ := hlocal test htest

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
