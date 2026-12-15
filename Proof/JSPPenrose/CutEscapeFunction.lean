import JSPPenrose.CutEscapeQuadratic
import JSPPenrose.LevelExpansionShift
import JSPPenrose.LocalNormalizedScalarEquation

/-! A smooth proper exhaustion with regular strictly mean-convex high levels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

open Filter Topology

lemma corrected (e : AsymptoticEnd X) :
    ∃ G : X → ℝ, C∞ G ∧ ∀ᶠ x in cocompact X, G =ᶠ[𝓝 x] radial e := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hi,-⟩ := exists_compact_between e.compactSet_isCompact isOpen_univ (subset_univ _)
  obtain ⟨f,hf,hz,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) e.compactSet_isCompact.isClosed hi (n := (⊤ : ℕ∞))
  let G := fun x => (1 - f x) * radial e x
  refine ⟨G,?_,?_⟩
  · intro x
    by_cases hx : x ∈ e.compactSet
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [mem_nhdsSet_iff_forall.mp hf x hx] with y hy
      simp [G,show f y = 1 from hy]
    · have hs : x ∈ e.chart.source := by rwa [e.chart_source]
      exact (contMDiffAt_const.sub (f.property x)).mul
        (e.toSmoothCoordinateChart.quadraticCoordinateRadius_smoothAt hs)
  · filter_upwards [hK.compl_mem_cocompact] with x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [G,hz y hy]

variable [ConnectedSpace X]
lemma exhaustion (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    ∃ G : X → ℝ, C∞ G ∧ Tendsto G (cocompact X) atTop ∧
      ∀ᶠ x in cocompact X, (𝓡∂ 3).IsInteriorPoint x ∧
        ∂₃ G x ≠ 0 ∧ 0 < d.levelMeanCurvature G x := by
  obtain ⟨G,hG,he⟩ := corrected e
  have ht (r : ℝ) (hr : e.radius ≤ r) : e.outerTail r ∈ cocompact X :=
    mem_cocompact.mpr ⟨_,e.isCompact_compl_outerTail d hd hk hr,by rw [compl_compl]⟩
  refine ⟨G,hG,tendsto_atTop.2 ?_,?_⟩
  · intro a
    let R := max e.radius (|a|+2)
    filter_upwards [he,ht R (le_max_left _ _)] with x hx hv
    rw [hx.eq_of_nhds]
    obtain ⟨z,hz,rfl⟩ := hv
    have hr : R < ‖z‖ := hz
    have hh : z ∈ e.chart.target := by rw [e.chart_target]; exact (le_max_left _ _).trans_lt hr
    change a ≤ 1/2 * ‖e.chart (e.chart.symm z)‖^2
    rw [e.chart.right_inv hh]
    nlinarith [le_abs_self a,le_max_right e.radius (|a|+2),sq_nonneg (‖z‖-1)]
  · obtain ⟨R,_,hr,hp⟩ := positive_tail e d hd
    filter_upwards [he,ht R hr,e.compactSet_isCompact.compl_mem_cocompact] with x hx hv hu
    have hs : x ∈ e.chart.source := by rwa [e.chart_source]
    have hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (radial e) x :=
      (e.toSmoothCoordinateChart.quadraticCoordinateRadius_smoothAt hs).of_le (by simp)
    have hm : d.levelMeanCurvature G x = d.levelMeanCurvature (radial e) x := by
      unfold SmoothInitialData.levelMeanCurvature SmoothInitialData.unitGradient
      rw [d.laplacian_eq_of_eventuallyEq hx hg,d.hessianTensor_eq_of_eventuallyEq hx hg,
        d.gradient_eq_of_eventuallyEq hx]
    rw [hm,mvfderiv_eq_of_eventuallyEq hx]
    exact ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (fun h => hu (e.boundary_subset h)),hp x hv⟩

end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
