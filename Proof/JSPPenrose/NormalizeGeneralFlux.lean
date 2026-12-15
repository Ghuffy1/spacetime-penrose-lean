import JSPPenrose.NormalizeFlux
import JSPPenrose.EndCoordinateFlux
import JSPPenrose.TwistCompactGreen
import JSPPenrose.EndJetPhysicalLimit

/-! Large cutoffs and the exact flux formula for an arbitrary smooth vector field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
local instance normalMeasurable : MeasurableSpace X := borel X
local instance normalBorel : BorelSpace X := ⟨rfl⟩

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

def unitTest (d : SmoothInitialData X) : Potentials d where
  u := fun _ => 1
  Y := fun _ => 0
  lapse := contMDiff_const
  shift := Bundle.contMDiff_zeroSection ℝ (SpatialTangent : X → Type _)

lemma large_cutoffs (hd : e.HasRequiredDecay d) :
    ∀ᶠ L in atTop, Plateau e (unitTest d) L := by
  apply plateau_large e hd
  apply (tendsto_const_nhds (x := (1:ℝ))).congr
  intro x
  simp [Potentials.N,unitTest]

def density (e : AsymptoticEnd X) (d : SmoothInitialData X) (V : SpatialVectorField X) (z : E) :=
  e.toSmoothCoordinateChart.volumeDensity d z • e.toSmoothCoordinateChart.vectorInCoordinates V z

lemma formula {g : E → ℝ} (h : FlatTest g L c) (J : Plateau e R L) (hv : Regular V) :
    (∫ x, mvfderiv (I := 𝓡∂ 3) (lifted e g c) x (V x) ∂d.volume) =
    ∫ y, fderiv ℝ g y (density e d V y) := by
  let W := 𝐶.vectorInCoordinates V
  let G := fun y => fderiv ℝ g y (W y)
  have hc : ContinuousOn G 𝐶.chart.target := by
    intro y hy
    exact ((h.smooth.continuous_fderiv (by simp)).continuousAt.clm_apply
      (coord_smooth 𝐶 hv hy).continuousAt).continuousWithinAt
  have hi : ∀ x ∈ 𝐶.chart.source, (𝓡∂ 3).IsInteriorPoint x :=
    fun _ hx => e.source_subset_interior hx
  have ht := 𝐶.integral_volumeDensity d hi G
    (𝐶.aestronglyMeasurable_coordinateVolume_of_continuousOn d hi hc)
  have hm : ∀ x, x ∉ 𝐶.chart.source →
      mvfderiv (I := 𝓡∂ 3) (lifted e g c) x (V x) = 0 := by
    intro x hx
    rw [h.outside J hx,zero_apply]
  have hn : ∀ y, y ∉ 𝐶.chart.target → fderiv ℝ g y (density e d V y) = 0 := by
    intro y hy
    change y ∉ e.chart.target at hy
    rw [e.chart_target,mem_ofPred_eq,not_lt] at hy
    rw [h.flat_zero (hy.trans_lt J.far),zero_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hn]
  refine Eq.trans ?_ (ht.trans ?_)
  · apply setIntegral_congr_fun 𝐶.chart.open_source.measurableSet
    intro x hx
    dsimp only
    rw [h.differential (e := e) hx]
    change fderiv ℝ g (𝐶.chart x) (push 𝐶 x (V x)) =
      fderiv ℝ g (𝐶.chart x) (push 𝐶 (𝐶.chart.symm (𝐶.chart x))
        (V (𝐶.chart.symm (𝐶.chart x))))
    rw [𝐶.chart.left_inv hx]
  apply setIntegral_congr_fun 𝐶.chart.open_target.measurableSet
  intro y _
  dsimp only
  rw [density,map_smul,smul_eq_mul]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
