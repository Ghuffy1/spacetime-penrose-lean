import JSPPenrose.VariationGreen

/-! Global smooth fields through any vector, obtained by a cutoff of a local section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

lemma through_vector (v : SpatialTangent x) : ∃ V : SpatialVectorField X, Regular V ∧ V x = v := by
  obtain ⟨s,hs,he⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡∂ 3) SpatialPoint
    (k := ∞) (V := (SpatialTangent : X → Type _)) v
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) x).mem_iff.mp
    (mem_interior_iff_mem_nhds.mpr hs |> isOpen_interior.mem_nhds)
  let V : SpatialVectorField X := FiberBundle.extend SpatialPoint v
  refine ⟨(b : X → ℝ) • V,?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contMDiffAt.smul_section (he.contMDiffAt (mem_interior_iff_mem_nhds.mp (hb hy)))
    apply (contMDiffAt_zeroSection ℝ (SpatialTangent : X → Type _) (x := y)).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hy] with z hz
    have h : b z = 0 := of_not_not fun h => hz (subset_closure h)
    simp [zeroSection,h]
  · change b x • FiberBundle.extend SpatialPoint v x = v
    rw [show b x = 1 from b.eventuallyEq_one.self_of_nhds,one_smul,FiberBundle.extend_apply_self]

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
