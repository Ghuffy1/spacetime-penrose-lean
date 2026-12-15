import JSPPenrose.SheetGradient
import JSPPenrose.ResponseSourceParity

/-! The principal response and the signed drift pairing are invariant after transport by reflection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ReflectedPairingsMeas : MeasurableSpace M := borel M
local instance ReflectedPairingsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap

omit [T2Space M] in
theorem pairings_under_reflection (R : SheetReflection data) (s z : ℝ) (x : M)
    (p v w : SpatialTangent x) :
    pairingOutputs A.n A.positive (pairingState data (R.map x) s z
      (-R.push x p) (R.push x v) (R.push x w)) =
    pairingOutputs A.n A.positive (pairingState data x s z p v w) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have norm : data.tangentNorm (R.map x) (-R.push x p) = data.tangentNorm x p := by
    rw [data.tangentNorm_eq_bundle_norm,norm_neg,← data.tangentNorm_eq_bundle_norm,R.push_norm]
  have dot (u : SpatialTangent x) :
      data.metric.inner (R.map x) (-R.push x p) (R.push x u) = -data.metric.inner x p u := by
    rw [map_neg]
    exact congrArg Neg.neg (R.metric x p u)
  have kv : data.secondFundamentalForm (R.map x) (-R.push x p) (R.push x v) =
      data.secondFundamentalForm x p v := by
    rw [map_neg]
    exact (congrArg Neg.neg (R.tensor x p v)).trans (neg_neg _)
  have kp : data.secondFundamentalForm (R.map x) (-R.push x p) (-R.push x p) =
      -data.secondFundamentalForm x p p := by
    rw [map_neg,map_neg]
    exact (neg_neg _).trans (R.tensor x p p)
  have d : data.metric.inner (R.map x) (R.push x v) (R.push x w) = data.metric.inner x v w :=
    R.metric _ _ _
  simp only [pairingState,pairingOutputs,norm,d,dot,kv,kp,mul_neg,neg_mul,neg_neg]

variable [ConnectedSpace M]

theorem matrix_drift_invariant (R : SheetReflection data) (h : A.Paired R) (i : ℝ × A.Input)
    (hz : i.2 ∈ A.evenInputs R.map) (e : A.ResponseEstimates i.1 i.2)
    (x : M) (hx : x ∈ interior A.cut) (v w : SpatialTangent x) :
    let E := A.cutMatrix i e
    let L := A.cutLoad i e
    (4 * E.weight (R.map x) * E.tensor (R.map x) (R.push x v) (R.push x w) =
      4 * E.weight x * E.tensor x v w) ∧
    data.metric.inner (R.map x) (L.drift (R.map x)) (R.push x v) =
      data.metric.inner x (L.drift x) v := by
  intro E L
  let F := (A.scalar i.1 i.2).val
  let Z := i.2.val.val
  have ht : R.map x ∈ interior A.cut := by
    change x ∈ R.map ⁻¹' interior A.cut
    rwa [A.paired_interior R h]
  have hf := ((A.solve_spec i.1 (A.decode i.2)).regular.contMDiffAt
    (mem_interior_iff_mem_nhds.mp ht)).mdifferentiableAt (by norm_num)
  have grad := R.gradient_odd F (A.odd_scalar R h i.1 i.2 hz) x hf
  have same : pairingOutputs A.n A.positive (pairingState data (R.map x) i.1 (Z (R.map x))
      (data.gradient F (R.map x)) (R.push x v) (R.push x w)) =
      pairingOutputs A.n A.positive (pairingState data x i.1 (Z x) (data.gradient F x) v w) := by
    rw [grad,show Z (R.map x) = Z x from hz x]
    exact A.pairings_under_reflection R _ _ _ _ _ _
  rw [original_pairings,original_pairings] at same
  constructor
  · change 4 * e.coefficient.weight (R.map x) *
        e.coefficient.tensor (R.map x) (R.push x v) (R.push x w) =
      4 * e.coefficient.weight x * e.coefficient.tensor x v w
    rw [e.weight_eq,e.tensor_eq]
    exact congrArg Prod.fst same
  · change data.metric.inner (R.map x) (-A.responseDrift i.1 i.2 (R.map x)) (R.push x v) =
      data.metric.inner x (-A.responseDrift i.1 i.2 x) v
    rw [map_neg,map_neg]
    exact congrArg Neg.neg (congrArg Prod.snd same)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
