import WeightedBallCeiling
import BallSobolevStep

/-! Express the nested-ball iteration using the physical chart weight. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Filter Set
open scoped Topology

/-- The constant is chosen before the weight, its individual supremum,
the centre and the scalar. The closed-ball moment and open-ball gains use
the same graph weight in Lebesgue volume. -/
theorem local_ceiling_from_graph_moments (r j₀ C mass : ℝ) (hr : 0<r) (hj : 1≤j₀) (hC : 0≤C) :
    ∃ B : ℝ, ∀ (x : SpatialPoint) (z X : SpatialPoint → ℝ),
      let K := closedBall x (2*r)
      ContinuousOn X K → (∀ y∈K, 1≤X y) → ContinuousOn z K →
      (∫ y in K, X y*Real.exp (2*z y))≤mass →
      (∀ k≥j₀, ∀ u v : ℝ, r≤u → u<v → v≤2*r →
        (∫ y in ball x u, X y*Real.exp ((11/5:ℝ)*k*z y))^(10/11:ℝ) ≤
          C*k^2*(1+((v-u)⁻¹)^2)*(∫ y in ball x v, X y*Real.exp (2*k*z y))) →
      ∀ y∈ball x r, z y≤B := by
  obtain ⟨B,iteration⟩ := local_ceiling_from_weighted_ball_energy r j₀ C mass hr hj hC
  refine ⟨B,?_⟩
  intro x z X K hX oneX hz start step
  have comp : IsCompact K := isCompact_closedBall _ _
  obtain ⟨raw,rawC,_,eq⟩ := extend_positive_ball_weight K comp.isClosed X hX
    (fun y hy => zero_lt_one.trans_le (oneX y hy))
  obtain ⟨N,upper⟩ := comp.bddAbove_image hX
  let H := max 1 N
  let w := fun y => max 1 (min H (raw y))
  have wc : Continuous w := continuous_const.max (continuous_const.min rawC)
  have wl (y : SpatialPoint) : 1≤w y := le_max_left _ _
  have wh (y : SpatialPoint) : w y≤H := max_le (le_max_left _ _) (min_le_left _ _)
  have agree : EqOn w X K := by
    intro y hy
    change max 1 (min H (raw y))=X y
    rw [eq hy,min_eq_right ((upper ⟨y,hy,rfl⟩).trans (le_max_right _ _)),max_eq_right (oneX y hy)]
  let μ : Measure SpatialPoint := volume.withDensity (fun y => ENNReal.ofReal (w y))
  have lo : (volume : Measure SpatialPoint)≤μ := by
    apply withDensity_one.symm.trans_le (withDensity_mono _)
    exact Eventually.of_forall fun y => by simpa using ENNReal.ofReal_le_ofReal (wl y)
  have hi : μ≤ENNReal.ofReal H • (volume : Measure SpatialPoint) :=
    (withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (wh y))).trans_eq (withDensity_const _)
  let : IsFiniteMeasureOnCompacts μ := ⟨fun {A} hA => (hi A).trans_lt (by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.measure_lt_top)⟩
  let : μ.IsOpenPosMeasure := ⟨fun U ho ne => ((ho.measure_pos volume ne).trans_le (lo U)).ne'⟩
  have transfer (S : Set SpatialPoint) (hs : MeasurableSet S) (sub : S⊆K) (a : ℝ) :
      (∫ y in S, Real.exp (a*z y) ∂μ)=∫ y in S, X y*Real.exp (a*z y) := by
    change (∫ y in S, Real.exp (a*z y) ∂volume.withDensity (fun q => ENNReal.ofReal (w q)))=_
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ wc.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
    apply setIntegral_congr_fun hs
    intro y hy
    change (ENNReal.ofReal (w y)).toReal • Real.exp (a*z y)=X y*Real.exp (a*z y)
    rw [ENNReal.toReal_ofReal (zero_le_one.trans (wl y)),smul_eq_mul,agree (sub hy)]
  apply iteration μ x z hz ((transfer K comp.measurableSet (fun _ h => h) 2).trans_le start)
  intro k hk u v hu gap hv
  have vin : ball x v⊆K := (ball_subset_ball hv).trans ball_subset_closedBall
  rw [transfer _ measurableSet_ball ((ball_subset_ball gap.le).trans vin),transfer _ measurableSet_ball vin]
  exact step k hk u v hu gap hv

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.local_ceiling_from_graph_moments
