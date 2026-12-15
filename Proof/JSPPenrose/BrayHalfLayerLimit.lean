import JSPPenrose.BrayHalfLayerExclusion

/-! Final asymptotic contradiction for a family of exterior interpolations. -/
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

local instance BrayHalfLayerLimitMeas : MeasurableSpace M := borel M
local instance BrayHalfLayerLimitBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


theorem eventually_excludes (h : EndField (c.metricInCoordinates D) q E)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (hp : ∀ p, 0 < D.scalarCurvature p) (hint : Integrable D.scalarCurvature D.volume)
    (hb : LowerCost D U B) (hg : Gap B E ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (data : SmoothInitialData M) (φ : M → ℝ),
      LayerChange D data U c a R ε φ → ∀ f g : M → ℝ, ¬ShellPair data U c R f g := by
  obtain ⟨Z,hZ,hz⟩ := chop_constant
  have hε := hg.pos
  let t := ε/(3*Z+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (3*Z+1)*t ≤ ε := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity : 3*Z+1 ≠ 0)]
  obtain ⟨ρ,hρ,C,hC,hs⟩ := selection ht
  have hρ' := hρ.1
  obtain ⟨b,hb',hsmall⟩ := ((eventually_ge_atTop (2*a)).and
    (eventually_smallTail h hint hg.pos)).exists
  have ha := he.positive
  have hab : a ≤ b := by linarith
  have he' := he.mono (by linarith : a ≤ b/2)
  have hcoord (f : M → ℝ) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) : ∃ F, OnTail c b f F := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using he'.coordinates hf
  filter_upwards [h.weighted_layer hC hg.pos,eventually_gt_atTop (b/ρ),
    eventually_gt_atTop (0:ℝ)] with R hw hr hR
  intro data φ hchange f g hpair
  obtain ⟨F,hF⟩ := hcoord f hpair.first
  obtain ⟨G,hG⟩ := hcoord g hpair.second
  obtain ⟨r,m,hsel⟩ := hs R hR F G hF.euclidean hG.euclidean
  exact (hchange.mono hab).excludes hi (he.mono hab) ho hp hint hsmall hb hg hz hZ ht'
    hpair hF hG hsel ((div_lt_iff₀ hρ').mp hr)
    (hw F G m r ρ t hF.euclidean.continuous hG.euclidean.continuous hsel)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
