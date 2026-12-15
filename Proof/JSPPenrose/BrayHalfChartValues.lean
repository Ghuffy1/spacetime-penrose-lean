import JSPPenrose.BrayHalfChartBand

/-! Smooth extension of an exterior chart restriction and intrinsic truncation. -/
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

local instance BrayHalfChartValuesMeas : MeasurableSpace M := borel M
local instance BrayHalfChartValuesBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


structure OnTail (c : SmoothCoordinateChart M) (a : ℝ) (f : M → ℝ)
    (F : SpatialPoint → ℝ) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f
  euclidean : ContDiff ℝ ∞ F
  agree : ∀ x : SpatialPoint, a < ‖x‖ → f (c.chart.symm x) = F x

theorem OnTail.germ (h : OnTail c a f F) (hx : a < ‖x‖) :
    f ∘ c.chart.symm =ᶠ[𝓝 x] F := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact h.agree _ hy

theorem Tail.coordinates (he : Tail U c a) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    ∃ F, OnTail c (2*a) f F := by
  have ha := he.positive
  let χ : ContDiffBump (0:SpatialPoint) := ⟨3*a/2,2*a,by positivity,by linarith⟩
  let F := fun x : SpatialPoint => (1-χ x) * f (c.chart.symm x)
  refine ⟨F,hf,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : a < ‖x‖
    · have hcs := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds (he.target _ hx))
      exact (contDiffAt_const.sub χ.contDiffAt).mul (hf.contMDiffAt.comp x hcs).contDiffAt
    apply (show ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0:ℝ)) x from
      contDiffAt_const).congr_of_eventuallyEq
    have hm : x ∈ ball (0:SpatialPoint) χ.rIn := by
      rw [mem_ball,dist_zero_right]
      change ‖x‖ < 3*a/2
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hm] with y hy
    simp [F,show χ y = 1 from hy]
  · intro x hx
    have hz := χ.zero_of_le_dist (x:=x) (by rw [dist_zero_right]; exact hx.le)
    simp [F,hz]

def cutTo (c : SmoothCoordinateChart M) (r m : ℝ) (f : M → ℝ) (p : M) :=
  m + extendEnd c 1 (zoom truncate r) p * (f p - m)

theorem cutTo_source (c : SmoothCoordinateChart M) (r m : ℝ) (f : M → ℝ)
    (hp : p ∈ c.chart.source) :
    cutTo c r m f p = m + zoom truncate r (c.chart p)*(f p-m) := by
  rw [cutTo,(extendEnd_source c 1 (zoom truncate r) hp).eq_of_nhds]
  rfl

theorem cutTo_zero (hr : 0 < r) (m : ℝ) (f : M → ℝ)
    (hp : p ∈ chartOuterTail c (r*(9/2))) : cutTo c r m f p = m := by
  have hh : r*(9/2) < ‖c.chart p‖ := hp.2
  rw [cutTo_source _ _ _ _ hp.1, zoom_zero truncate hr,zero_mul,add_zero]
  change r*(35/8) ≤ ‖c.chart p‖
  linarith

theorem cutTo_core (hr : 0 < r) (m : ℝ) (f : M → ℝ)
    (hp : p ∉ chartOuterTail c (r*(33/8))) : cutTo c r m f p = f p := by
  by_cases hs : p ∈ c.chart.source
  · have hh : ‖c.chart p‖ ≤ r*(33/8) := le_of_not_gt fun ht => hp ⟨hs,ht⟩
    rw [cutTo_source _ _ _ _ hs,zoom_one truncate hr hh]
    ring
  simp [cutTo,extendEnd,hs]

theorem Tail.end_value (he : Tail U c a) (hr : a ≤ r*4)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (m : ℝ) :
    EndValue U (cutTo c r m f) m := by
  have hr' : 0 < r := by linarith only [he.positive,hr]
  have hs := extendEnd_smooth c 1 _ (smooth_zoom truncate.contDiff r) he.proper
    (fun _ hx => zoom_one truncate hr' (show _ ≤ r*(33/8) by linarith))
  refine ⟨contMDiff_const.add (hs.mul (hf.sub contMDiff_const)),
    _,he.compact (r*(9/2)),fun p hp hn => ?_⟩
  exact cutTo_zero hr' m f (by by_contra h; exact hn ⟨subset_closure hp,h⟩)

theorem OnTail.chopped (h : OnTail c a f F) (he : Tail U c a) (hr : a ≤ r*4) (m : ℝ) :
    OnTail c a (cutTo c r m f) (chop r m F) := by
  refine ⟨(he.end_value hr h.smooth m).smooth,chop_smooth h.euclidean _ _,?_⟩
  intro x hx
  have ht := he.target x hx
  rw [cutTo_source _ _ _ _ (c.chart.map_target ht),c.chart.right_inv ht,h.agree x hx]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
