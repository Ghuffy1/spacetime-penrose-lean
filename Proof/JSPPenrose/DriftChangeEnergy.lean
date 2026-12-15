import JSPPenrose.ResponseWitness
import JSPPenrose.ResponsePairings

/-! A uniform variation of the drift controls its energy functional on the completed space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance DriftChangeEnergyMeas : MeasurableSpace M := borel M
local instance DriftChangeEnergyBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem cut_magnitude_bound :
    ∃ D ≥ (0:ℝ), ∀ ε ≥ (0:ℝ), ∀ L : ContinuousIntrinsicMixedLoad data (interior A.cut),
      (∀ x ∈ interior A.cut, data.tangentNorm x (L.drift x) ≤ ε) →
        ‖L.magnitudeLp‖ ≤ ε*D := by
  let U := interior A.cut
  have hc : MemLp (U.indicator (fun _ => (1:ℝ))) 2 data.volume :=
    memLp_indicator_const 2 isOpen_interior.measurableSet.nullMeasurableSet (1:ℝ)
      (Or.inr A.cut_volume_lt_top.ne)
  let b := hc.toLp (U.indicator (fun _ => (1:ℝ)))
  refine ⟨‖b‖,norm_nonneg _,?_⟩
  intro ε he L bd
  have hL : (L.magnitudeLp : M → ℝ) =ᵐ[data.volume] L.magnitude := L.drift_memLp.coeFn_toLp
  rw [← Real.norm_of_nonneg he,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hL,hc.coeFn_toLp,Lp.coeFn_smul ε b] with x hx hy hz
  change ‖(L.magnitudeLp : M → ℝ) x‖ ≤ ‖(ε • b : Lp ℝ 2 data.volume) x‖
  rw [hx,hz,Pi.smul_apply,smul_eq_mul]
  unfold b
  rw [hy]
  change ‖U.indicator (fun y => data.tangentNorm y (L.drift y)) x‖ ≤ _
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,indicator_of_mem hu,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (data.tangentNorm_nonneg x _),abs_of_nonneg he]
    exact bd x hu
  rw [indicator_of_notMem hu,indicator_of_notMem hu,mul_zero]

variable [ConnectedSpace M]

theorem response_load_change (i j : ℝ × A.Input) (a : A.ResponseWitness i) (b : A.ResponseWitness j)
    (D : ℝ) (hd : ‖(A.loadChange i j a b).magnitudeLp‖ ≤ D) :
    |(A.cutLoad j b.e).functional A.compactInterior (b.u-a.u) -
     (A.cutLoad i a.e).functional A.compactInterior (b.u-a.u)| ≤
      A.bulkError i j + D*‖b.u-a.u‖ := by
  let L := A.loadChange i j a b
  have id : L.functional A.compactInterior =
      (A.cutLoad j b.e).functional A.compactInterior -
      (A.cutLoad i a.e).functional A.compactInterior :=
    ContinuousIntrinsicMixedLoad.difference_functional A.compactInterior _ _ _
  rw [← sub_apply,← id]
  change |inner ℝ L.bulkLp (valueMap data A.compactInterior (b.u-a.u)) +
    (L.generatorFunctional A.compactInterior).fromCompletion (b.u-a.u)| ≤ _
  exact (abs_add_le _ _).trans (add_le_add (A.response_bulk_change i j a b)
    ((completed_drift_bound A.compactInterior L _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))

theorem change_drift_point (i j : ℝ × A.Input) (a : A.ResponseWitness i) (b : A.ResponseWitness j)
    (x : M) :
    data.tangentNorm x ((A.loadChange i j a b).drift x) =
      data.tangentNorm x (A.responseDrift j.1 j.2 x - A.responseDrift i.1 i.2 x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change data.tangentNorm x (-A.responseDrift j.1 j.2 x - -A.responseDrift i.1 i.2 x) = _
  rw [neg_sub_neg,data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm,norm_sub_rev]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
