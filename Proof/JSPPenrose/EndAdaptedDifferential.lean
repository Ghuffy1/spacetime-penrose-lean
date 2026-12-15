import JSPPenrose.EndAdaptedChart

/-! Exact first derivatives in the restriction and linear end chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Restriction

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}

open Patch.Chart Twist


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)



variable (c : SmoothCoordinateChart X) (J : E ≃L[ℝ] E)

open Develop

lemma adapted_differential (hz : z ∈ (O.adapted c J).chart.target) (a : E) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) i ((O.adapted c J).chart.symm z)
      ((O.adapted c J).inverseDifferential z a) : E) =
    (c.inverseDifferential (J.symm z) (J.symm a) : E) := by
  let D := O.adapted c J
  have he : (i ∘ D.chart.symm) =ᶠ[𝓝 z] (c.chart.symm ∘ J.symm) := by
    filter_upwards [D.chart.open_target.mem_nhds hz] with y hy using O.adapted_inverse c J hy
  have hh := ((D.inverse_smooth _ hz).contMDiffAt
    (D.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (O.smooth _).mdifferentiableAt (by simp) (x := D.chart.symm z)
  have hx := ((O.adapted_target c J z).mp hz).1
  have hc := ((c.inverse_smooth _ hx).contMDiffAt
    (c.chart.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have ht := mfderiv_comp_apply z hi hh a
  have ha := mfderiv_comp_apply z hc J.symm.differentiableAt.mdifferentiableAt a
  rw [mfderiv_eq_fderiv,J.symm.fderiv] at ha
  rw [he.mfderiv_eq] at ht
  exact ht.symm.trans ha

def physicalForm (R : Potentials d) (x : X) (a b : E) : ℝ :=
  d.metric.inner x a b + d.metric.inner x (R.Y x) a * d.metric.inner x (R.Y x) b / R.N x

lemma adapted_form (hz : z ∈ (O.adapted c J).chart.target) (a b : E) :
    form (O.adapted c J) P.h z a b =
      physicalForm R (c.chart.symm (J.symm z))
        (c.inverseDifferential (J.symm z) (J.symm a))
        (c.inverseDifferential (J.symm z) (J.symm b)) := by
  rw [form_at,S.quotient,O.first,O.first,O.first,O.shift,← O.norm]
  let D := O.adapted c J
  let F : E → E := (mfderiv (𝓡∂ 3) (𝓡∂ 3) i (D.chart.symm z)) ∘ (D.inverseDifferential z)
  change physicalForm R (i ((O.adapted c J).chart.symm z)) (F a) (F b) = _
  have hf (v : E) : F v = (c.inverseDifferential (J.symm z) (J.symm v) : E) :=
    O.adapted_differential c J hz v
  rw [hf,hf,O.adapted_inverse c J hz]

end Robinson.Restriction

end JSPPenrose.FixedProfileJet.ExhaustionData
