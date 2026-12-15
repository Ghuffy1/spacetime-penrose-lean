import JSPPenrose.HorizonFaceChart

/-! Two-sided smooth representatives of the physical metric, lapse and shift at a boundary point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch.Chart

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}
local notation "C" => extChartAt (𝓡∂ 3) o
open BoundaryPoint


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

def gram (d : SmoothInitialData X) (o x : X) : Develop.Form E :=
  (d.metric.inner x).bilinearComp (diff (extChartAt (𝓡∂ 3) o) x).inverse
    (diff (extChartAt (𝓡∂ 3) o) x).inverse

lemma gram_apply (d : SmoothInitialData X) (o x : X) (v w : E) :
    gram d o x v w =
      d.metric.inner x (axes (extChartAt (𝓡∂ 3) o) v x) (axes (extChartAt (𝓡∂ 3) o) w x) := rfl

lemma gram_reg (d : SmoothInitialData X) (hc : Coordinate C x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Develop.Form E) ∞ (gram d o) x := by
  apply contMDiffAt_bilinear_of_evaluations
  intro v w
  simp only [gram_apply]
  exact tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt (hc.axes_reg v) (hc.axes_reg w)

lemma gram_inv (d : SmoothInitialData X) (hc : Coordinate C x) :
    (gram d o x).IsInvertible := by
  let L := gram d o x
  have hi : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    have hz : axes C v x ≠ 0 := by
      intro hh
      have he := hc.axes_right v
      rw [hh,map_zero] at he
      exact hn he.symm
    have hh := d.metric.pos x _ hz
    change L v = 0 at hv
    change 0 < L v v at hh
    rw [hv,zero_apply] at hh
    exact lt_irrefl _ hh
  have hr : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

structure Fields (R : Potentials d) (o : X) where
  G : E → Develop.Form E
  u : E → ℝ
  Y : E → E
  g_reg : ContDiff ℝ ∞ G
  u_reg : ContDiff ℝ ∞ u
  y_reg : ContDiff ℝ ∞ Y
  g_eq : G =ᶠ[𝓝[U] (extChartAt (𝓡∂ 3) o o)] gram d o ∘ (extChartAt (𝓡∂ 3) o).symm
  u_eq : u =ᶠ[𝓝[U] (extChartAt (𝓡∂ 3) o o)] R.u ∘ (extChartAt (𝓡∂ 3) o).symm
  y_eq : Y =ᶠ[𝓝[U] (extChartAt (𝓡∂ 3) o o)] (fun x => diff (extChartAt (𝓡∂ 3) o) x (R.Y x)) ∘ (extChartAt (𝓡∂ 3) o).symm

theorem extend_fields (R : Potentials d) (o : X) : Nonempty (Fields R o) := by
  obtain ⟨G,hG,hg⟩ := extend_local ((valid o).mono fun _ hc => gram_reg d hc)
  obtain ⟨u,hu,he⟩ := extend_local (o := o) (Eventually.of_forall R.lapse)
  have hy : ∀ᶠ y in 𝓝 o, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, E) ∞
      (fun x => diff (extChartAt (𝓡∂ 3) o) x (R.Y x)) y := by
    filter_upwards [valid o] with y hc
    exact hc.reg.mvfderiv (R.shift y) (by simp)
  obtain ⟨Y,hY,h'⟩ := extend_local hy
  exact ⟨⟨G,u,Y,hG,hu,hY,hg,he,h'⟩⟩

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
