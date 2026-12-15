import JSPPenrose.PreparedDirichletNorm

/-! Continuity of point values and of the length of the physical gradient
as both the field and the base point vary, including the two end faces. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

namespace Field
open Filter Metric

theorem continuous_value (A : PreparedHolderProblem data) :
    Continuous (fun x : A.Field × A.cut => x.1.val x.2.val) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1
  · exact fun f => f.regular.continuousOn.domRestrict
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (dist_bound f g p.property).1

theorem continuous_slope (A : PreparedHolderProblem data) :
    Continuous (fun x : A.Field × A.cut => data.tangentNorm x.2.val (x.1.grad x.2.val)) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1
  · exact fun f => (data.gradientWithin_norm_continuousOn A.uniqueMDiff f.regular).domRestrict
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro f g
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    apply le_trans _ (dist_bound f g p.property).2
    simp only [data.tangentNorm_eq_bundle_norm]
    exact abs_norm_sub_norm_le _ _

theorem continuous_height (A : PreparedHolderProblem data) :
    Continuous (fun pair : (A.Field × A.Field) × A.cut =>
      truncationHeight data A.cut pair.1.1.val pair.1.2.val A.n A.positive pair.2.val) := by
  have value := (continuous_value A).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun x : (A.Field × A.Field) × A.cut => (x.1.2,x.2)))
  have slope := (continuous_slope A).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun x : (A.Field × A.Field) × A.cut => (x.1.1,x.2)))
  exact (CoupledWarp.profileHeight_contDiff (V := ℝ) A.n A.positive).continuous.comp
    (value.prodMk slope)

end Field
end JSPPenrose.FixedProfileJet.PreparedHolderProblem
