import JSPPenrose.ExhaustionFluxIdentity
import JSPPenrose.ReflectedPairings
import JSPPenrose.SheetVolume

/-! Reflection preserves the pairing of the current with any invariant test, for an odd first field and an even second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


omit [T2Space M] in
theorem cutoff_even (R : SheetReflection data) (h : R.Exchanges P.c P.b) (r d : ℝ) :
    P.radialCutoff r d ∘ R.map = P.radialCutoff r d := by
  funext x
  simp only [Function.comp_apply]
  have hd := P.geom.disjoint
  classical
  have g := R.exchange_reverse h
  by_cases hx : x ∈ P.c.chart.source
  · have hy := (h.1 x).mpr hx
    have hn : R.map x ∉ P.c.chart.source := fun k => Set.disjoint_left.mp hd k hy
    simp only [radialCutoff,ite_eq_left hx,ite_eq_left hy,ite_eq_right hn,h.2 x hx]
  by_cases hy : x ∈ P.b.chart.source
  · have hk := (g.1 x).mpr hy
    simp only [radialCutoff,ite_eq_left hk,ite_eq_right hx,ite_eq_left hy,g.2 x hy]
  simp only [radialCutoff,h.1,g.1,ite_eq_right hx,ite_eq_right hy]

omit [T2Space M] in
theorem physical_pairings (R : SheetReflection data) (s z : ℝ) (x : M)
    (p v w : SpatialTangent x) :
    pairingOutputs P.n P.positive (pairingState data (R.map x) s z
      (-R.push x p) (R.push x v) (R.push x w)) =
    pairingOutputs P.n P.positive (pairingState data x s z p v w) := by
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


variable {P}

theorem LocalLimit.action_even (G : P.LocalLimit) (J : SheetReflection data)
    (o : ∀ p, G.F (J.map p) = -G.F p) (e : ∀ p, G.Z (J.map p) = G.Z p)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ φ) (h : φ ∘ J.map = φ) (p : M) :
    G.action φ (J.map p) = G.action φ p := by
  have same (v w : SpatialTangent p) :
      pairingOutputs P.n P.positive (pairingState data (J.map p) 0 (G.Z (J.map p))
        (data.gradient G.F (J.map p)) (J.push p v) (J.push p w)) =
      pairingOutputs P.n P.positive (pairingState data p 0 (G.Z p) (data.gradient G.F p) v w) := by
    rw [J.gradient_odd G.F o p ((G.regular.1 _).mdifferentiableAt one_ne_zero),e]
    exact P.physical_pairings J _ _ _ _ _ _
  have a := same (data.gradient G.Z p) (data.gradient φ p)
  have b := same (data.gradient φ p) (data.gradient G.Z p)
  simp only [original_pairings,physical_parameter] at a b
  unfold LocalLimit.action
  rw [← J.gradient_pull G.Z p ((G.regular.2 _).mdifferentiableAt one_ne_zero),
    ← J.gradient_pull φ p ((hφ _).mdifferentiableAt (by simp)),h,show G.Z ∘ J.map = G.Z from funext e]
  exact congrArg₂ (·+·) (congrArg Prod.fst a) (congrArg Prod.snd b)

end JSPPenrose.FixedProfileJet.ExhaustionData
