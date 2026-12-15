import JSPPenrose.DevelopSmoothLimit
import JSPPenrose.ConeFormInverse
import JSPPenrose.ConeChartDecay

/-! The limiting map is a smooth local isometry on every interior coordinate neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

def developed : SpatialPoint → SpatialPoint := J.limit ∘ c.chart.symm

theorem family :
    Develop.Family (Ultrafilter.of atTop) c.chart.target (form c D.g)
      (J.target c) (J.rescale c) (J.developed c) where
  opened := c.chart.open_target
  source := fun _ hy => form_smooth c D.g hy
  inverse := fun _ hy => form_inverse c D.g hy
  regular := by
    intro y hy
    have hl := Filter.prod_mono (Ultrafilter.of_le (atTop : Filter (Index M))) (le_refl (𝓝 y))
    filter_upwards [(J.ready_near c hy).filter_mono hl] with z hz
    exact ⟨J.rescale_smooth c hz, (J.target_smooth c hz).differentiableAt (by simp),
      form_symm J.chart D.g (J.raw c z.1 z.2), J.preserves c hz⟩
  flat := fun _ hy => (J.flat c hy).mono_left
    (Filter.prod_mono (Ultrafilter.of_le _) le_rfl)
  decay := fun _ hy => (J.decay c hy).mono_left
    (Filter.prod_mono (Ultrafilter.of_le _) le_rfl)
  limit := fun y _ => J.point_tendsto (c.chart.symm y)

lemma smooth (hy : y ∈ c.chart.target) : ContDiffAt ℝ ∞ (J.developed c) y :=
  (J.family c).smooth.contDiffAt (c.chart.open_target.mem_nhds hy)

theorem preserves_limit (hy : y ∈ c.chart.target) :
    Develop.Preserves (form c D.g y) (Develop.euclidean SpatialPoint)
      (fderiv ℝ (J.developed c) y) := (J.family c).metric hy

lemma joint (hy : y ∈ c.chart.target) :
    Tendsto (fun z : Index M × SpatialPoint => J.rescale c z.1 z.2)
      ((Ultrafilter.of (atTop : Filter (Index M)) : Filter (Index M)) ×ˢ 𝓝 y)
      (𝓝 (J.developed c y)) := (J.family c).joint hy

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
