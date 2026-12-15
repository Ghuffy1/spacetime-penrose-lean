import JSPPenrose.GeneratorReflection

/-! Reflection symmetry of a weighted form passes from the coefficient tensor to the energy completion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

variable [T2Space M]
local instance refFormMeas : MeasurableSpace M := borel M
local instance refFormBorel : BorelSpace M := ⟨rfl⟩
open OuterAtlas

open ManifoldMixedGraph IntrinsicH1
variable {U : Set M} (hc : IsCompact (closure U)) (hu : R.map ⁻¹' U = U)

omit [T2Space M] in
theorem off_gradient (a : EnergyGenerator data U hc) {x : M} (hx : x ∉ U) :
    data.gradient (EnergyGenerator.toSmooth data hc a) x = 0 := by
  have germ := generator_zero_near_artificial_boundary (EnergyGenerator.toSmooth data hc a) hx
  rw [data.gradient_eq_of_eventuallyEq germ]
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  simp only [mvfderiv_zero,map_zero]

def InvariantForm (E : ContinuousIntrinsicWeightedCoefficient data U) : Prop :=
  ∀ x ∈ U, ∀ v w : SpatialTangent x,
    4*E.weight (R.map x)*E.tensor (R.map x) (R.push x v) (R.push x w) =
    4*E.weight x*E.tensor x v w

theorem form_generators (hm : MeasurePreserving R.map data.volume data.volume)
    (E : ContinuousIntrinsicWeightedCoefficient data U) (hi : R.InvariantForm E)
    (a b : EnergyGenerator data U hc) :
    E.pairing hc (R.pullGen hc hu a) (R.pullGen hc hu b) = E.pairing hc a b := by
  rw [ContinuousIntrinsicWeightedCoefficient.pairing,ContinuousIntrinsicWeightedCoefficient.pairing]
  rw [← R.integral_pull hm (E.density (EnergyGenerator.toSmooth data hc a)
    (EnergyGenerator.toSmooth data hc b))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ContinuousIntrinsicWeightedCoefficient.density,← R.pullGen_gradient hc hu a x,
    ← R.pullGen_gradient hc hu b x]
  by_cases hx : x ∈ U
  · exact (hi _ hx _ _).symm
  rw [off_gradient hc (R.pullGen hc hu b) hx,map_zero,map_zero,map_zero,mul_zero,mul_zero]

theorem invariant_form (hm : MeasurePreserving R.map data.volume data.volume)
    (E : ContinuousIntrinsicWeightedCoefficient data U) (hi : R.InvariantForm E)
    (u v : IntrinsicH1 data U hc) :
    E.form hc (R.pullEnergy hc hu u) (R.pullEnergy hc hu v) = E.form hc u v := by
  have c := R.pullEnergy_continuous hc hu
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro a
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro b
  rw [R.pullEnergy_coe hc hu hm,R.pullEnergy_coe hc hu hm,
    ContinuousIntrinsicWeightedCoefficient.form_coe,ContinuousIntrinsicWeightedCoefficient.form_coe]
  exact R.form_generators hc hu hm E hi a b

end JSPPenrose.FixedProfileJet.SheetReflection
