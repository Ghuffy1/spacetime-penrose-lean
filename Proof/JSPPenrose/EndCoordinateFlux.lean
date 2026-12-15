import JSPPenrose.EndCompactTest

/-! The intrinsic conserved flux equals the Euclidean integral of a density-weighted vector field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

variable {g : E → ℝ} {c : ℝ}

local notation "C" => AsymptoticEnd.toSmoothCoordinateChart e

def rawFlux (e : AsymptoticEnd X) (R : Potentials d) (y : E) :=
  e.toSmoothCoordinateChart.volumeDensity d y •
    e.toSmoothCoordinateChart.vectorInCoordinates (electric R) y

omit [T2Space X] in
lemma raw_smooth (hy : y ∈ e.chart.target) :
    ContDiffAt ℝ ∞ (rawFlux e R) y :=
  ((C).volumeDensity_contDiffAt d hy).smul (coord_smooth C (electric_reg R) hy)

namespace FlatTest
variable (h : FlatTest g L c) (D : Plateau e R L)

include h in
lemma flat_zero {y : E} (hy : ‖y‖ < L) : fderiv ℝ g y = 0 := by
  have hh : g =ᶠ[𝓝 y] fun _ => c := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
    exact h.flat _ hz
  rw [hh.fderiv_eq,fderiv_const_apply]

include h D in
lemma formula :
    (∫ x, mvfderiv (I := 𝓡∂ 3) (lifted e g c) x (electric R x) ∂d.volume) =
    ∫ y, fderiv ℝ g y (rawFlux e R y) := by
  let W := (C).vectorInCoordinates (electric R)
  let G := fun y => fderiv ℝ g y (W y)
  have hc : ContinuousOn G (C).chart.target := by
    intro y hy
    exact ((h.smooth.continuous_fderiv (by simp)).continuousAt.clm_apply
      (coord_smooth C (electric_reg R) hy).continuousAt).continuousWithinAt
  have hi : ∀ x ∈ (C).chart.source, (𝓡∂ 3).IsInteriorPoint x :=
    fun _ hx => e.source_subset_interior hx
  have ht := (C).integral_volumeDensity d hi G
    ((C).aestronglyMeasurable_coordinateVolume_of_continuousOn d hi hc)
  have hm : ∀ x, x ∉ (C).chart.source →
      mvfderiv (I := 𝓡∂ 3) (lifted e g c) x (electric R x) = 0 := by
    intro x hx
    rw [h.outside D hx,zero_apply]
  have hn : ∀ y, y ∉ (C).chart.target → fderiv ℝ g y (rawFlux e R y) = 0 := by
    intro y hy
    change y ∉ e.chart.target at hy
    rw [e.chart_target,mem_ofPred_eq,not_lt] at hy
    rw [h.flat_zero (hy.trans_lt D.far),zero_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hn]
  refine Eq.trans ?_ (ht.trans ?_)
  · apply setIntegral_congr_fun (C).chart.open_source.measurableSet
    intro x hx
    dsimp only
    rw [h.differential (e := e) hx]
    change fderiv ℝ g ((C).chart x) (push C x (electric R x)) =
      fderiv ℝ g ((C).chart x) (push C ((C).chart.symm ((C).chart x))
        (electric R ((C).chart.symm ((C).chart x))))
    rw [(C).chart.left_inv hx]
  apply setIntegral_congr_fun (C).chart.open_target.measurableSet
  intro y _
  dsimp only
  rw [rawFlux,map_smul,smul_eq_mul]

end FlatTest
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
