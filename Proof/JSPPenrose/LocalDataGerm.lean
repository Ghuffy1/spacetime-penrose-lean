import JSPPenrose.ConformalConnection
import JSPPenrose.LocalNormalizedScalarEquation

/-! Locality of the Levi-Civita connection for two data sets on the same manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open FiberBundle
variable {D : SmoothInitialData M} {p : M}

structure SameNear (data D : SmoothInitialData M) (p : M) : Prop where
  metric : ∀ᶠ z in 𝓝 p, data.metric.inner z = D.metric.inner z
  tensor : ∀ᶠ z in 𝓝 p, data.secondFundamentalForm z = D.secondFundamentalForm z

theorem SameNear.near (h : SameNear data D p) : ∀ᶠ z in 𝓝 p, SameNear data D z :=
  (eventually_eventually_nhds.mpr h.metric).and
    (eventually_eventually_nhds.mpr h.tensor) |>.mono fun _ hz => ⟨hz.1,hz.2⟩

theorem SameNear.pair (h : SameNear data D p) (X Y : SpatialVectorField M) :
    mvfderiv (I := 𝓡∂ 3) (fun z => data.metric.inner z (X z) (Y z)) p =
    mvfderiv (I := 𝓡∂ 3) (fun z => D.metric.inner z (X z) (Y z)) p := by
  apply mvfderiv_eq_of_eventuallyEq
  filter_upwards [h.metric] with z hz
  rw [hz]

theorem SameNear.connection (h : SameNear data D p) {Y : SpatialVectorField M}
    (hy : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun z => TotalSpace.mk' SpatialPoint z (Y z)) p) :
    data.connection Y p = D.connection Y p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  ext y
  apply injective_inner_mdifferentiableAt_section (𝓡∂ 3) SpatialPoint (SpatialTangent : M → Type _) p
  funext Z hz
  have hx := mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint y
  have ha := data.connection_pairing_koszul hx hy hz
  have hb := D.connection_pairing_koszul hx hy hz
  simp only [extend_apply_self,h.pair,h.metric.self_of_nhds] at ha hb
  exact ha.trans hb.symm

end JSPPenrose.RestCorrection
