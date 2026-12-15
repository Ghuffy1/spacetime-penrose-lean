import JSPPenrose.PhysicalIntrinsicMetric
import JSPPenrose.CompactModificationCharges
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.LocalCoordinateScalarCurvature
import JSPPenrose.PhysicalADMEnergy

/-! Identification of intrinsic curvature, differentiated decay and actual ADM fluxes from the chart formulas. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.deformed_scalar (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (c : SmoothCoordinateChart M)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    (G.deformed hp).scalarCurvature (c.chart.symm y) =
      coordinateScalarCurvature (P.physical c G.F G.Z) y :=
  (c.scalarCurvature_eq_coordinates (G.deformed hp) hy).trans
    (coordinateScalarCurvature_congr (G.deformed_germ hp c hy))

theorem LocalLimit.intrinsic_positive (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (h : ∀ c : SmoothCoordinateChart M, ∀ y ∈ c.chart.target,
      0 < coordinateScalarCurvature (P.physical c G.F G.Z) y) (p : M) :
    0 < (G.deformed hp).scalarCurvature p := by
  obtain ⟨c,_,_,_,src,_,_,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have eq := G.deformed_scalar hp c (c.chart.map_source src)
  rw [c.chart.left_inv src] at eq
  exact eq.symm ▸ h c _ (c.chart.map_source src)

theorem LocalLimit.deformed_decay (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {n : ℕ} {q : ℝ} (hd : TensorDecay n q (fun y => P.physical e G.F G.Z y-1)) :
    TensorDecay n q (fun y => e.metricInCoordinates (G.deformed hp) y - 1) := by
  obtain ⟨s,_,h⟩ := P.exterior_region e he
  apply tensorDecay_of_coordinate_tail_eq (radius:=s) _ hd
  exact fun y hy => congrArg (fun A => A-1) (G.deformed_coordinates hp e (h y hy).1)

theorem LocalLimit.deformed_flux (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    admEnergyFlux (e.metricInCoordinates (G.deformed hp)) =ᶠ[atTop]
      admEnergyFlux (P.physical e G.F G.Z) := by
  obtain ⟨s,hs,h⟩ := P.exterior_region e he
  filter_upwards [eventually_gt_atTop s] with r hr
  exact (admFluxes_eq_on_coordinate_tail (firstTensor:=0) (secondTensor:=0) s
    (fun y hy => G.deformed_coordinates hp e (h y hy).1) (fun _ _ => rfl) (hs.trans hr) hr).1

theorem LocalLimit.intrinsic_energy (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {E L : ℝ} (hE : Tendsto (admEnergyFlux (e.metricInCoordinates data)) atTop (𝓝 E))
    (hL : Tendsto (G.outFlux e) atTop (𝓝 L)) :
    Tendsto (admEnergyFlux (e.metricInCoordinates (G.deformed hp))) atTop (𝓝 (E-L/(8*Real.pi))) :=
  (G.physical_energy hp he hrate hE hL).congr' (G.deformed_flux hp he).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
