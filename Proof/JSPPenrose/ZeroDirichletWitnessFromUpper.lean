module

public import JSPPenrose.ZeroDirichletProfileC1Witness
public import JSPPenrose.ZeroDirichletProfileStructure

/-! Retain the original forcing and reflected equation with the odd representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet NonlinearEvans ViscousJangReflection

theorem exists_zero_witness_of_upper_coefficients
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius radius : ℝ) (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip slopeBound : ℝ)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hprescribedLip : 0 ≤ prescribedLip) (hslopeBound : 0 ≤ slopeBound)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (hcoercive : ∀ point, 0 ≤ point normal → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column,
      |matrix point row column| ≤ matrixBound)
    (hmatrix : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (hdensityLowerAt : ∀ point, 0 ≤ point normal → densityLower ≤ density point)
    (hdensityUpperAt : ∀ point, 0 ≤ point normal → |density point| ≤ densityUpper)
    (hdensity : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |density first - density second| ≤ densityLip * ‖first - second‖)
    (hprescribed : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖)
    (graph : H1amb (ball base outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball base outerRadius ∩ upperHalfSpace normal))
    (hgradient : ∀ᵐ point ∂volume.restrict (ball base outerRadius ∩ upperHalfSpace normal),
      ‖vectorOfClasses (fun index => graph index.succ) point‖ ≤ slopeBound)
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∫ point in ball base radius ∩ upperHalfSpace normal,
          inner ℝ (metricViscousProfileFlux scale hscale
            (fun point => positiveMatrixFrame (matrix point)) density prescribed 0 point
              (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
            ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point) :
    ∃ witness : ZeroDirichletProfileC1Witness normal base outerRadius radius scale hscale
        matrix density prescribed graph sourceBound slopeBound,
      witness.upper_forcing = forcing := by
  obtain ⟨vectorLip, hvectorLip, spatialLip, hspatialLip, hmatrixContinuous, hdensityContinuous,
    hprescribedContinuous, hcontinuous, _hzero, hlipschitz, hspatial⟩ :=
    exists_zero_dirichlet_reflected_profile_bounds normal scale hscale matrix density prescribed
      ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip
      hellipticity hdensityLower hdensityUpper hmatrixBound hmatrixLip hdensityLip hprescribedLip
      hpositive hcoercive hentries hmatrix hmixed hdensityLowerAt hdensityUpperAt hdensity hprescribed
  have hdensityPositive (point : SpatialPoint) (_hpoint : point ∈ closedBall base radius) :
      0 < evenExtension normal density point :=
    hdensityLower.trans_le ((reflectedDensity_bounds normal density densityLower densityUpper
      hdensityLowerAt hdensityUpperAt point).1)
  obtain ⟨weak, hforce⟩ := exists_zero_dirichlet_profile_weak_data normal base hbase outerRadius radius hradius hradii
      scale hscale matrix density prescribed slopeBound hslopeBound hpositive vectorLip spatialLip
    hvectorLip hspatialLip hmatrixContinuous hdensityContinuous hprescribedContinuous
    hdensityPositive hcontinuous hlipschitz hspatial graph hgraph hgradient forcing sourceBound
    hsourceBound hforcing hequation

  obtain ⟨witness, hw⟩ := exists_zero_dirichlet_profile_C1_witness hbase hradius hradii hsourceBound weak
  refine ⟨witness, ?_⟩
  change witness.toZeroDirichletProfileWeakData.upper_forcing = forcing
  rw [hw, hforce]

end
end JSPPenrose.CoupledWarp
