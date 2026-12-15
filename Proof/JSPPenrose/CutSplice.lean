import JSPPenrose.CutTotal
import JSPPenrose.AMOuterGradOp

/-! Local changes to a scalar competitor preserve the boundary condition. -/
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

variable {η : X → ℝ}

def splice (η v f : X → ℝ) (x : X) := η x * v x + (1 - η x) * f x

lemma convex (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    t * a + (1-t) * b ∈ Icc (0:ℝ) 1 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg ht.1 ha.1) (mul_nonneg ht' hb.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left ha.2 ht.1,mul_le_mul_of_nonneg_left hb.2 ht']

lemma Admissible.splice (h : Admissible f) (he : SmoothUnit η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) (hv : SmoothUnit v) :
    Admissible (Cuts.splice η v f) := by
  refine ⟨⟨(he.1.mul hv.1).add ((contMDiff_const.sub he.1).mul h.unit.1),
    fun y => convex (he.2 y) (hv.2 y) (h.unit.2 y)⟩,?_,?_⟩
  · exact (hc.mul_right).add (h.compact.mul_left)
  intro x hx
  have hn : x ∉ tsupport η := fun hy =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hi hy) hx
  filter_upwards [h.face x hx,(isClosed_tsupport η).isOpen_compl.mem_nhds hn] with y hy hy'
  have he : η y = 0 := of_not_not fun hn => hy' (subset_closure hn)
  simp [Cuts.splice,he,hy]

omit [T2Space X] in
lemma triangle (D : SmoothInitialData X) (x : X) (a b : SpatialTangent x) :
    D.tangentNorm x (a+b) ≤ D.tangentNorm x a + D.tangentNorm x b := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨D.metric.toRiemannianMetric⟩
  rw [D.tangentNorm_eq_bundle_norm,D.tangentNorm_eq_bundle_norm,D.tangentNorm_eq_bundle_norm]
  exact norm_add_le _ _

omit [T2Space X] in
lemma splice_grad (D : SmoothInitialData X) (he : SmoothUnit η) (hv : SmoothUnit v)
    (hf : SmoothUnit f) (x : X) :
    D.gradient (splice η v f) x = η x • D.gradient v x + (1 - η x) • D.gradient f x +
      (v x - f x) • D.gradient η x := by
  have h₀ : C∞ (fun _ : X => (1:ℝ)) := contMDiff_const
  have hz : D.gradient (fun _ => 1) x = 0 := by
    rw [D.gradient_eq_zero_iff,mvfderiv_const]
  have hv' : C∞ (fun y => η y * v y) := he.1.mul hv.1
  have hf' : C∞ (fun y => (1 - η y) * f y) := (h₀.sub he.1).mul hf.1
  unfold splice
  rw [JSPPenrose.AMOuter.Gradient.grad_add D hv' hf',
    D.gradient_mul η v x (he.1.mdifferentiable (by simp) _) (hv.1.mdifferentiable (by simp) _),
    D.gradient_mul _ f x ((h₀.sub he.1).mdifferentiable (by simp) _) (hf.1.mdifferentiable (by simp) _),
    D.gradient_sub _ η h₀ he.1,hz,zero_sub,smul_neg,sub_smul (v x) (f x)]
  abel

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
