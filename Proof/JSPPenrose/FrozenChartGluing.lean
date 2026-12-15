import JSPPenrose.FrozenChartRepresentative
import JSPPenrose.FiniteGradientHolder

/-! Glue local solutions of the variational equation up to the closed cut.
The overlap argument uses almost everywhere equality only on the interior.
It preserves a full ambient coordinate germ of the gradient at each point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.ManifoldMixedGraph
open Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance frozenGlueMeasurableSpace : MeasurableSpace M := borel M
local instance frozenGlueBorelSpace : BorelSpace M := ⟨rfl⟩

def CutHolderGerm (D : Set M) (Z : M → ℝ) (p : M) : Prop :=
  ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧
    ∃ r > (0 : ℝ), ∃ w : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 w (ball (e.chart p) r) ∧
      EqOn Z (w ∘ e.chart) (e.representativeNeighborhood (ball (e.chart p) r) ∩ D) ∧
      ∃ K α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
        HolderOnWith K α (gradient w) (ball (e.chart p) r)

theorem glue_frozen_representatives [SecondCountableTopology M]
    (data : SmoothInitialData M) (D : Set M) (dense : closure (interior D) = D)
    (f : M → ℝ) (rep : ∀ p ∈ D, FrozenChartRepresentative data D f p) :
    ∃ Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z D ∧
      Z =ᵐ[data.volume.restrict (interior D)] f ∧
      (∀ p ∉ interior D, Z p = 0) ∧ ∀ p ∈ D, CutHolderGerm D Z p := by
  classical
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨Y,_,ae,unique⟩ :=
    ContinuousRepresentativeGluing.exists_relative_continuous_representative
      (measure := data.volume) D (by rw [dense]) f (by
        intro p hp
        obtain ⟨e,z,r,_,hit,w,hw,hwf,_⟩ := rep p hp
        have C := e.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1
          (by norm_num) w hw
        exact ⟨_,e.isOpen_representativeNeighborhood isOpen_ball,hit,_,
          C.continuousOn.mono inter_subset_left,hwf⟩)
  let Z := D.indicator Y
  have eq : EqOn Z Y D := fun _ h => Set.indicator_of_mem h Y
  have facts (p : M) (hp : p ∈ D) :
      ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z D p ∧
      (p ∉ interior D → Z p = 0) ∧ CutHolderGerm D Z p := by
    obtain ⟨e,z,r,_,hit,w,hw,hwf,hzero,hpartial⟩ := rep p hp
    let U := e.representativeNeighborhood (ball z r)
    have op : IsOpen U := e.isOpen_representativeNeighborhood isOpen_ball
    have C := e.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1
      (by norm_num) w hw
    have agree : EqOn Z (w ∘ e.chart) (U ∩ D) :=
      (eq.mono inter_subset_right).trans (unique U op _ (C.continuousOn.mono inter_subset_left) hwf)
    refine ⟨?_,?_,?_⟩
    · have nb : U ∩ D ∈ 𝓝[D] p :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hit)) self_mem_nhdsWithin
      exact (C.contMDiffAt (op.mem_nhds hit)).contMDiffWithinAt.congr_of_eventuallyEq_of_mem
        (Filter.mem_of_superset nb agree) hp
    · intro outside
      rw [agree ⟨hit,hp⟩]
      exact hzero p ⟨hit,by rw [isOpen_interior.frontier_eq,dense]; exact ⟨hp,outside⟩⟩
    · obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp
        (isOpen_ball.mem_nhds (show e.chart p ∈ ball z r from hit.2))
      obtain ⟨s,hs,le,α,pos,one,K,hold⟩ := exists_gradient_holder_of_partial_bounds
        (e.chart p) hρ w (by
          intro i
          obtain ⟨a,ha,L,hL,bnd⟩ := hpartial i
          exact ⟨a,ha,L,hL,fun x hx y hy => bnd x (sub hx) y (sub hy)⟩)
      have smaller := (ball_subset_ball le).trans sub
      exact ⟨e,hit.1,s,hs,w,hw.mono smaller,fun _ h => agree ⟨⟨h.1.1,smaller h.1.2⟩,h.2⟩,
        K,α,pos,one,hold⟩
  refine ⟨Z,fun p hp => (facts p hp).1,?_,?_,fun p hp => (facts p hp).2.2⟩
  · refine Filter.EventuallyEq.trans ?_ ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
    exact eq (interior_subset hy)
  · intro p outside
    by_cases h : p ∈ D
    · exact (facts p h).2.1 outside
    · exact Set.indicator_of_notMem h Y

end JSPPenrose.ManifoldMixedGraph
