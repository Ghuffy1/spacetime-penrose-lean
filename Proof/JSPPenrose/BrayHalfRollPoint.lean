import JSPPenrose.BrayHalfRollSame
import JSPPenrose.BrayHalfRollParam
import JSPPenrose.BrayHalfRollBudget
import JSPPenrose.BrayHalfRollTrace

/-! Uniform pointwise cost on a small patch of the compact transition strip. -/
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

local instance BrayHalfRollPointMeas : MeasurableSpace M := borel M
local instance BrayHalfRollPointBorel : BorelSpace M := ⟨rfl⟩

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

variable {s₀ τ : ℝ} {H : FoldBox D₁ g r J}

def RegionCost (D : SmoothInitialData M) (H : FoldBox D₁ g r J) (φ : M → ℝ)
    (δ : ℝ) (b : S) (v : Params S) : Prop :=
  0 < v.1 → 0 ≤ v.2.1 → 2*v.1 < r →
    ∀ D₂, Retimed H D₂ v.1 → LocalCost D D₁ D₂ φ δ (H.localChart b) (location J v)

theorem point_cost (H : FoldBox D₁ g r J)
    (hD : ∀ p, 0 < D.scalarCurvature p)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ)
    (hp : ∀ p, 0 < φ p) (hm : ∀ p, g p = 0 → D₁.levelMeanCurvature g p < 0)
    (hδ : 0 < δ) (ht : 0 ≤ τ) (z : S) :
    ∀ᶠ v in 𝓝 ((0,τ,z) : Params S), RegionCost D H φ δ z v := by
  let o : Params S := (0,τ,z)
  let c := H.localChart z
  let V := location J
  let X := c.chart ∘ V
  let Y := fun v : Params S => shifted (X v) v.1 v.2.1
  let G := c.metricInCoordinates D₁
  have hu : V o ∈ c.chart.source := first_chart H τ z
  have hx : X o ∈ c.chart.target := c.chart.map_source hu
  have h₀ : X o 0 = 0 :=
    (location_limit H τ z).self_of_nhds.2.trans (zero_mul τ)
  have hy : Y o = X o := by
    unfold Y shifted setTime shift
    simp only [show o.1 = 0 from rfl,zero_mul,h₀,sub_zero,zero_smul,add_zero]
  have hv : ContinuousAt V o := location_cont H τ z
  have hx' : ContinuousAt X o := (c.chart.continuousAt hu).comp hv
  have hy' : ContinuousAt Y o := next_cont hx' continuousAt_fst continuousAt_snd.fst
  have hn : Rounding.trace G (X o) < 0 := negative_trace H hg hm hx h₀
  have hsc : D₁.scalarCurvature (V o) = coordinateScalarCurvature G (X o) := by
    simpa only [X,comp_apply,c.chart.left_inv hu] using c.scalarCurvature_eq_coordinates D₁ hx
  have ht' : ContinuousAt (fun v : Params S => v.2.1) o := continuousAt_snd.fst
  have hs' : ContinuousAt (fun v : Params S => v.1) o := continuousAt_fst
  have hb := budget hx' hy' ((c.metricInCoordinates_contDiffAt D hx).continuousAt.comp hx')
    (D₁.scalarCurvature_smooth.continuous.continuousAt.comp hv)
    (D.scalarCurvature_smooth.continuous.continuousAt.comp hv) ht' hs'
    ((state_cont hx hφ).comp hx') (c.metricInCoordinates_posDef D₁ hx)
    (c.metricInCoordinates_posDef D hx) (c.metricInCoordinates_contDiffAt D₁ hx)
    hy hsc (hD _) (hp _) hδ rfl ht hn
  filter_upwards [hb,location_limit H τ z] with v hv₁ hv₂
  intro hv₀ hτ hr D₂ hr₂
  have ht₁ : X v 0 = v.1 * v.2.1 := hv₂.2
  have he : Y v = FoldBox.retime (roll v.1) (X v) := by
    rw [FoldBox.retime,ht₁,(roll_jet hv₀ hτ).1]
    rfl
  have ht₂ : Y v ∈ c.chart.target := he.symm ▸
    H.target_retime (roll_profile hv₀ hr) z (c.chart.map_source hv₂.1)
  have hc := hv₁ hv₀ hτ ht₁ he (c.metricInCoordinates_contDiffAt D₁ ht₂)
    (symmetric D₁ c (Y v)) (c.metricInCoordinates_posDef D₁ ht₂).det_pos.ne'
    (c.metricInCoordinates D₂) (hr₂.germ (c.chart.map_source hv₂.1))
  have hsc₂ : coordinateScalarCurvature (c.metricInCoordinates D₂) (X v) =
      D₂.scalarCurvature (V v) := by
    simpa only [X,V,comp_apply,c.chart.left_inv hv₂.1] using
      (c.scalarCurvature_eq_coordinates D₂ (c.chart.map_source hv₂.1)).symm
  rw [hsc₂] at hc
  exact comparison_cost hφ hv₂.1 hc

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
