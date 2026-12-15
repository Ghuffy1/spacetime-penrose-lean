import JSPPenrose.BrayHalfEndFold

/-! A reflecting replacement in a compact set suffices for the exterior spectral estimate. -/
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

local instance BrayHalfSeamEstimateMeas : MeasurableSpace M := borel M
local instance BrayHalfSeamEstimateBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


structure SeamComparison (D data : SmoothInitialData M) (U : Set M) (c : SmoothCoordinateChart M)
    (a ε : ℝ) (φ : M → ℝ) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ
  positive : ∀ p, 0 < φ p
  one : ∀ p ∈ chartOuterTail c a, φ p = 1
  metric : ∀ p ∈ chartOuterTail c a, data.metric.inner p = D.metric.inner p
  core : ∀ R ≥ a, ∀ f : M → ℝ, ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f →
    (1-ε)*coreEnergy D U c R (φ*f) ≤ coreEnergy data U c R f

variable [SigmaCompactSpace M]

theorem SeamComparison.extend (h : SeamComparison D data U c a ε φ)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (ha : a ≤ R/2) :
    LayerChange D (Interpolation.flatEnd data he ha) U c a R ε φ := by
  refine ⟨h.smooth,h.positive,h.one,?_,?_⟩
  · intro x hx
    rw [Interpolation.end_coordinates data he ha (he.target _ hx)]
    have hg : c.metricInCoordinates data x = c.metricInCoordinates D x := by
      ext i j
      rw [SmoothCoordinateChart.metricInCoordinates,SmoothCoordinateChart.metricInCoordinates,
        h.metric _ (he.map_target hx)]
    exact congrArg (fun A : CovariantTensor => zoom blend R x • (A-1)+1) hg
  · intro f hf
    rw [Interpolation.same_core data he ha hi ho hf]
    exact h.core _ ha f hf

theorem SeamComparison.contradiction (h : SeamComparison D data U c a ε φ)
    (hD : EndField (c.metricInCoordinates D) q E) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hint : Integrable D.scalarCurvature D.volume) (hb : LowerCost D U B) (hg : Gap B E ε)
    (A : BrayFold data U) (hd : Disjoint A.O (chartOuterTail c a))
    (hn : data.volume (frontier U) = 0) (hz : ∀ p, data.secondFundamentalForm p = 0) :
    False := by
  obtain ⟨R,hR,hr⟩ := ((eventually_excludes hD hi he A.open_side hp hint hb hg).and
    (eventually_ge_atTop (2*a))).exists
  have ha : a ≤ R/2 := by linarith
  obtain ⟨f,g,hfg⟩ := Interpolation.pair A he ha hd hi hn hz
  exact hR _ _ (h.extend hi he A.open_side ha) f g hfg

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
