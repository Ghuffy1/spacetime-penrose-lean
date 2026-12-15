import JSPPenrose.PhysicalScaledWeights

/-! An inverse-cube bound for the second derivatives of the second field and the third derivatives of the first field on either differentiated end. -/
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


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.systemVector_C3 (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ i,
      ContDiffAt ℝ 3 ((P.endFields e G.F G.Z).systemVector i) x := by
  filter_upwards [(P.end_conditions e he).1] with x hx
  obtain ⟨hf,hz⟩ := G.smooth_chart hp e hx
  intro i
  cases i with
  | none => exact hz.of_le (by simp)
  | some k => exact (hf.fderiv_right (m:=3) (by simp)).clm_apply contDiffAt_const

theorem LocalLimit.systemVector_rate (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) :
    ∃ B > (0:ℝ), ∀ᶠ x in cocompact SpatialPoint, ∀ i,
      |jetVector (P.endFields e G.F G.Z).systemVector i x| ≤ B/‖x‖^2 := by
  obtain ⟨B,hB,r,_,hb⟩ := G.end_jet_rate hp he hrate
  let U := P.endFields e G.F G.Z
  refine ⟨B,hB,?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop r] with x hx
  rintro ⟨i,_|k⟩
  · exact (norm_le_pi_norm (Exterior.grad U.z x) i).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb x hx))
  exact (Matrix.norm_apply_le_norm (hess U.f x) (i:=i) (j:=k)).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb x hx))

theorem LocalLimit.end_third_rate (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) {q : ℝ} (hq : 1/2 < q)
    (hg : TensorDecay 3 q (fun x => e.metricInCoordinates data x - 1)) :
    ∃ C > (0:ℝ), ∀ᶠ x in cocompact SpatialPoint,
      (∀ i j, |partialD i (partialD j (G.Z ∘ e.chart.symm)) x| ≤ C/‖x‖^3) ∧
      ∀ i j k, |partialD i (partialD j (partialD k (G.F ∘ e.chart.symm))) x| ≤ C/‖x‖^3 := by
  let U := P.endFields e G.F G.Z
  let V := jetVector U.systemVector
  have h := G.regular_end hp he hrate (by norm_num : (0:ℝ)<1/2) (by norm_num) hrate
  obtain ⟨hf,hv⟩ := G.end_powers he
  obtain ⟨B,hB,hb⟩ := G.systemVector_rate hp he hrate
  have h₁ := end_weight_rate he (by norm_num : (0:ℝ)<4) (by norm_num : (3:ℝ)<4) U.scale_le
  have hβ := mul_pos (by norm_num : (0:ℝ)<2) P.hβ
  have h₂ := SlowRate.zero_rate.mp (end_weight_rate he hβ hβ U.scale_le)
  have ht := coupled_third_rate h hg hq hp hf hv (G.systemVector_C3 hp he) hB hb h₁ h₂
  refine ⟨20000*(4*B+1),by positivity,?_⟩
  filter_upwards [ht] with x hx
  have h₃ (i j) : |partialD i (V j) x| ≤ 20000*(4*B+1) / ‖x‖^3 :=
    (norm_le_pi_norm (Exterior.grad (V j) x) i).trans
      ((norm_le_pi_norm (fun l => Exterior.grad (V l) x) j).trans hx)
  exact ⟨fun i j => h₃ i (j,none),fun i j k => h₃ i (j,some k)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
