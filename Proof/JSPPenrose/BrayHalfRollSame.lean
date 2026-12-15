import JSPPenrose.BrayHalfRollCost
import JSPPenrose.BrayHalfRollScaled

/-! On patches away from the retained crease the two metrics agree locally. -/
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

local instance BrayHalfRollSameMeas : MeasurableSpace M := borel M
local instance BrayHalfRollSameBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

omit [T2Space M] in
theorem on_chart (D : SmoothInitialData M) (hp : p ∈ c.chart.source)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    c.volumeDensity D (c.chart p) * Capacity.density D f p =
      Rounding.form (c.metricInCoordinates D (c.chart p))
        (coordinateScalarCurvature (c.metricInCoordinates D) (c.chart p))
        (localState c f (c.chart p)) := by
  have hx := c.chart.map_source hp
  have he := state_value D hx hf
  rw [c.scalarCurvature_eq_coordinates D hx,c.chart.left_inv hp] at he
  exact he.symm

omit [T2Space M] in
theorem same_cost (hD : ∀ p, 0 < D.scalarCurvature p) (hδ : 0 < δ)
    (φ : M → ℝ) (hp : p ∈ c.chart.source)
    (he : c.metricInCoordinates D₂ =ᶠ[𝓝 (c.chart p)] c.metricInCoordinates D₁) :
    LocalCost D D₁ D₂ φ δ c p := by
  intro f hf
  rw [on_chart D₂ hp hf,on_chart D₁ hp hf,he.eq_of_nhds,coordinateScalarCurvature_congr he]
  exact le_add_of_nonneg_right (mul_nonneg (c.volumeDensity_nonneg _ _)
    (mul_nonneg hδ.le (density_nn hD _ _)))

omit [T2Space M] in
theorem outside_same (hD : ∀ p, 0 < D.scalarCurvature p) (hδ : 0 < δ)
    (φ : M → ℝ) (hp : p ∈ c.chart.source)
    (he : ∀ᶠ q in 𝓝 p, D₂.metric.inner q = D₁.metric.inner q) :
    ∀ᶠ q in 𝓝 p, LocalCost D D₁ D₂ φ δ c q := by
  filter_upwards [he.eventually_nhds,c.chart.open_source.mem_nhds hp] with q hq hx
  apply same_cost hD hδ φ hx
  have ht := c.chart.map_source hx
  have hu : Tendsto c.chart.symm (𝓝 (c.chart q)) (𝓝 q) := by
    simpa only [c.chart.left_inv hx] using (c.chart.symm.continuousAt ht).tendsto
  filter_upwards [hu.eventually hq] with y hy
  ext i j
  rw [SmoothCoordinateChart.metricInCoordinates,SmoothCoordinateChart.metricInCoordinates,hy]

def Retimed (H : FoldBox D₁ g r J) (D₂ : SmoothInitialData M) (s : ℝ) : Prop :=
  ∀ b x, x ∈ (H.localChart b).chart.target →
    (H.localChart b).metricInCoordinates D₂ x =
      (H.localChart b).metricInCoordinates D₁ (FoldBox.retime (roll s) x)

variable {s₀ : ℝ} {H : FoldBox D₁ g r J}

omit [T2Space M] in
theorem Retimed.germ (h : Retimed H D₂ s₀) (hx : x ∈ (H.localChart b).chart.target) :
    (H.localChart b).metricInCoordinates D₂ =ᶠ[𝓝 x]
      (H.localChart b).metricInCoordinates D₁ ∘ FoldBox.retime (roll s₀) :=
  ((H.localChart b).chart.open_target.eventually_mem hx).mono (h b)

theorem Retimed.late (h : Retimed H D₂ s₀)
    (hD : ∀ p, 0 < D.scalarCurvature p) (hδ : 0 < δ)
    (φ : M → ℝ) (hs : 0 < s₀) (hp : p ∈ (H.localChart b).chart.source)
    (ht : 2*s₀ < g p) :
    LocalCost D D₁ D₂ φ δ (H.localChart b) p := by
  apply same_cost hD hδ φ hp
  have hu : 2*s₀ < (H.localChart b).chart p 0 := (H.chart_value b hp).symm ▸ ht
  have hn : Continuous (fun x : SpatialPoint => x 0) := by fun_prop
  filter_upwards [h.germ ((H.localChart b).chart.map_source hp),
    hn.continuousAt.eventually (lt_mem_nhds hu)] with y hy hty
  rw [hy,comp_apply,FoldBox.retime,roll_late hs (le_trans (le_of_lt hty) (le_abs_self _))]
  simp [setTime,shift]

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
