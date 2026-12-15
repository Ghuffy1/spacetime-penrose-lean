import JSPPenrose.BrayHalfLayerStore
import JSPPenrose.CoordinateConstraintLocality

/-! Effect of an interior change of metric followed by interpolation on a far annulus. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfLayerChangeMeas : MeasurableSpace M := borel M
local instance BrayHalfLayerChangeBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


structure LayerChange (D data : SmoothInitialData M) (U : Set M) (c : SmoothCoordinateChart M)
    (a R ε : ℝ) (φ : M → ℝ) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ
  positive : ∀ p, 0 < φ p
  one : ∀ p ∈ chartOuterTail c a, φ p = 1
  metric : ∀ x : SpatialPoint, a < ‖x‖ →
    c.metricInCoordinates data x = bend (c.metricInCoordinates D) R x
  core : ∀ f : M → ℝ, ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f →
    (1-ε)*coreEnergy D U c (R/2) (φ*f) ≤ coreEnergy data U c (R/2) f

namespace LayerChange
variable (h : LayerChange D data U c a R ε φ)
include h

theorem compare (ht : SmallTail D c a ε) (hx : a < ‖x‖) :
    ComparableAt data c x :=
  ht.comparison _ hx _ (by rw [h.metric _ hx]; exact bend_norm _ _ _)

theorem values (he : Tail U c a) (hf : OnTail c a f F) :
    OnTail c a (φ*f) F := by
  refine hf.congr he (h.smooth.mul hf.smooth) ?_
  intro p hp
  simp [h.one _ hp]

theorem potential_eq (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (ha : a < R/2) (hf : OnTail c a f F) :
    scalarPart data (annulus c (R/2) R) f =
      potential (Shell.transition R) (curvature (bend (c.metricInCoordinates D) R)) F := by
  rw [hf.scalar hi data (he.mono ha.le) ha.le]
  apply setIntegral_congr_fun (band_meas (R/2) R)
  intro x hx
  have hg : c.metricInCoordinates data =ᶠ[𝓝 x] bend (c.metricInCoordinates D) R :=
    coordinate_tail_germ a h.metric (ha.trans hx.1)
  simp only [Shell.curvature,coordinateScalarCurvature_congr hg,hg.eq_of_nhds]

theorem upper (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (ha : a < R/2) (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hs : ShellPair data U c R f g)
    (hlo : -(16*Real.pi*E+ε)*m^2 - ε*Shell.store u R F G ≤
        potential (Shell.transition R) (curvature (bend (c.metricInCoordinates D) R)) F +
          potential (Shell.transition R) (curvature (bend (c.metricInCoordinates D) R)) G) :
    8*((1-ε)*sumCore D U c (R/2) (φ*f) (φ*g) +
      pairKinetic data (annulus c (R/2) R) f g + farCost data c R f g) ≤
        (16*Real.pi*E+ε)*m^2 + ε*Shell.store u R F G := by
  have hR := he.positive.trans ha
  have hb : sumCore data U c R f g + farCost data c R f g ≤ 0 := hs.bound
  rw [sumCore_split data he ha.le (by linarith) hf.smooth hg.smooth,
    h.potential_eq hi he ha hf,h.potential_eq hi he ha hg] at hb
  unfold sumCore at *
  linarith only [hb,hlo,h.core f hf.smooth,h.core g hg.smooth]

end LayerChange

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
