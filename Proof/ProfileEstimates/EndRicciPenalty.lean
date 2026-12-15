module

public import ProfileEstimates.InteriorHeightComparison
public import JSPPenrose.CoordinateCurvatureJets
public import JSPPenrose.LocalCoordinateScalarCurvature
public import JSPPenrose.DecayContractions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CollarCoordinates Matrix Filter Set SmoothCoordinateChart
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

private theorem scaled_christoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (r : ℝ) (i j k : SpatialIndex) :
    metricChristoffelJet m (r • F) i j k = r*metricChristoffelJet m F i j k := by
  unfold metricChristoffelJet
  rw [mul_div_assoc',Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]; ring

private theorem scaled_dchristoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (S : SpatialIndex → SpatialIndex → CovariantTensor) (r : ℝ) (i j k l : SpatialIndex) :
    metricChristoffelDerivativeJet m (r • F) (r^2 • S) i j k l =
      r^2*metricChristoffelDerivativeJet m F S i j k l := by
  unfold metricChristoffelDerivativeJet
  rw [mul_div_assoc',Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  have h : (∑ a, ∑ b, m⁻¹ j a * (r*F i a b)*m⁻¹ b z) =
      r*(∑ a, ∑ b, m⁻¹ j a * F i a b * m⁻¹ b z) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

private theorem scaled_ricci (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (S : SpatialIndex → SpatialIndex → CovariantTensor) (r : ℝ) (i j : SpatialIndex) :
    metricRicciJet m (r • F) (r^2 • S) i j = r^2*metricRicciJet m F S i j := by
  unfold metricRicciJet
  simp only [scaled_christoffel,scaled_dchristoffel,mul_add,Finset.mul_sum,mul_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem partialEntry_sub_identity (g : TensorField) (d i j : SpatialIndex) :
    partialDerivative d (fun y => (g y - 1) i j) = partialDerivative d (fun y => g y i j) := by
  funext x
  simp only [partialDerivative,Matrix.sub_apply,fderiv_sub_const]

private theorem rescaled_metric_jets (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdec : e.HasRequiredDecay data) :
    let g := e.metricInCoordinates data
    Tendsto (fun x => ‖x‖ • (fun i => tensorPartialDerivative i g x)) (cocompact SpatialPoint) (𝓝 0) ∧
    Tendsto (fun x => ‖x‖^2 • (fun i j => tensorPartialDerivative i (tensorPartialDerivative j g) x))
      (cocompact SpatialPoint) (𝓝 0) := by
  intro g
  obtain ⟨q,hq,⟨C,hC,R,hR,hbound⟩,_⟩ := (e.hasRequiredDecay_iff_coordinatePartial data).mp hdec
  have hlim : Tendsto (fun x : SpatialPoint => C*‖x‖^(-q)) (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (show 0 < q by linarith)).comp tendsto_norm_cocompact_atTop).const_mul C
  have hlarge : ∀ᶠ x : SpatialPoint in cocompact SpatialPoint, R < ‖x‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop R
  constructor
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hlarge] with x hx
    have h := hbound 1 (by norm_num) x hx ![i] j k
    change |partialDerivative i (fun y => (g y - 1) j k) x| ≤ _ at h
    rw [partialEntry_sub_identity] at h
    change |‖x‖*partialDerivative i (fun y => g y j k) x| ≤ _
    rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
    convert mul_le_mul_of_nonneg_left h (norm_nonneg x) using 1
    rw [mul_left_comm]
    congr 1
    calc ‖x‖^(-q) = ‖x‖^((1:ℝ) + -(q+↑(1:ℕ))) := by congr 1; norm_num
         _ = _ := by rw [Real.rpow_add (hR.trans hx),Real.rpow_one]

  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun l => ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    filter_upwards [hlarge] with x hx
    have h := hbound 2 (by norm_num) x hx ![i,j] k l
    change |partialDerivative i (partialDerivative j (fun y => (g y - 1) k l)) x| ≤ _ at h
    rw [partialEntry_sub_identity] at h
    change |‖x‖^2 * partialDerivative i (partialDerivative j (fun y => g y k l)) x| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    convert mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖) using 1
    rw [mul_left_comm]
    congr 1
    calc ‖x‖^(-q) = ‖x‖^((2:ℝ) + -(q+↑(2:ℕ))) := by congr 1; norm_num
         _ = _ := by rw [Real.rpow_add (hR.trans hx),Real.rpow_two]


/-- The intrinsic-coordinate Ricci matrix, rescaled by the square of the
end radius, tends to zero under the stated order-two metric decay. -/
theorem rescaled_end_ricci_tendsto_zero (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdec : e.HasRequiredDecay data) :
    Tendsto (fun x => ‖x‖^2 • e.tensorComponents data.ricciTensor x)
      (cocompact SpatialPoint) (𝓝 0) := by
  let g := e.metricInCoordinates data
  let F := fun x i => tensorPartialDerivative i g x
  let S := fun x i j => tensorPartialDerivative i (tensorPartialDerivative j g) x
  let m₀ := ((1 : CovariantTensor),(0 : SpatialIndex → CovariantTensor),(0 : SpatialIndex → SpatialIndex → CovariantTensor))
  obtain ⟨hF,hS⟩ := rescaled_metric_jets e data hdec
  have hpar := (e.metricInCoordinates_tendsto_one data hdec).prodMk_nhds (hF.prodMk_nhds hS)
  have hinv : ContinuousAt (fun m : CovariantTensor => m⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hlarge : ∀ᶠ x : SpatialPoint in cocompact SpatialPoint, e.radius < ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually_gt_atTop e.radius
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let J := fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) =>
    metricRicciJet m.1 m.2.1 m.2.2 i j
  have hinv' : ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1⁻¹) m₀ :=
    (show ContinuousAt (fun m : CovariantTensor => m⁻¹) m₀.1 from hinv).comp
      (show ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1) m₀ from continuousAt_fst)
  have hcont : ContinuousAt J m₀ := by
    let T := CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor)
    have hi (a b : SpatialIndex) : ContinuousAt (fun m : T => m.1⁻¹ a b) m₀ :=
      ((continuous_apply b).continuousAt).comp (((continuous_apply a).continuousAt).comp hinv')
    have hf (a b d : SpatialIndex) : ContinuousAt (fun m : T => m.2.1 a b d) m₀ := by dsimp [T]; fun_prop
    have hs (a b d l : SpatialIndex) : ContinuousAt (fun m : T => m.2.2 a b d l) m₀ := by dsimp [T]; fun_prop
    have hch (a b d : SpatialIndex) : ContinuousAt (fun m : T => metricChristoffelJet m.1 m.2.1 a b d) m₀ := by
      unfold metricChristoffelJet
      apply ContinuousAt.div_const
      apply tendsto_finsetSum Finset.univ
      intro l _
      exact (hi a l).mul (((hf b l d).add (hf d b l)).sub (hf l b d))
    have hdch (a b d z : SpatialIndex) : ContinuousAt (fun m : T => metricChristoffelDerivativeJet m.1 m.2.1 m.2.2 a b d z) m₀ := by
      unfold metricChristoffelDerivativeJet
      apply ContinuousAt.div_const
      apply tendsto_finsetSum Finset.univ
      intro l _
      apply ContinuousAt.add
      · apply ContinuousAt.mul _ (((hf d l z).add (hf z d l)).sub (hf l d z))
        apply ContinuousAt.neg
        apply tendsto_finsetSum Finset.univ
        intro u _
        apply tendsto_finsetSum Finset.univ
        intro v _
        exact ((hi b u).mul (hf a u v)).mul (hi v l)
      · exact (hi b l).mul (((hs a d l z).add (hs a z d l)).sub (hs a l d z))
    unfold J metricRicciJet
    apply ContinuousAt.add
    · apply tendsto_finsetSum Finset.univ
      intro u _
      exact (hdch u u i j).sub (hdch j u i u)
    · apply tendsto_finsetSum Finset.univ
      intro u _
      apply tendsto_finsetSum Finset.univ
      intro v _
      exact ((hch u u v).mul (hch v i j)).sub ((hch u j v).mul (hch v i u))


  have h := hcont.tendsto.comp hpar
  have hz : J m₀ = 0 := by simp [J,m₀,metricRicciJet,metricChristoffelJet,metricChristoffelDerivativeJet]
  rw [hz] at h
  apply h.congr'
  filter_upwards [hlarge] with x hx
  have htar : x ∈ e.chart.target := by rw [e.chart_target]; exact hx
  change metricRicciJet (g x) (‖x‖ • F x) (‖x‖^2 • S x) i j = ‖x‖^2 * e.tensorComponents data.ricciTensor x i j
  rw [scaled_ricci]
  congr 1
  have hric := e.ricciTensor_eq_coordinates data i j htar
  rw [e.coordinateVector_in_chart i htar,e.coordinateVector_in_chart j htar] at hric
  trans coordinateRicci (e.metricInCoordinates data) x i j
  swap; exact hric.symm
  unfold metricRicciJet coordinateRicci
  simp_rw [partialDerivative_coordinateChristoffel (e.metricInCoordinates_contDiffAt data htar)
    (e.metricInCoordinates_posDef data htar).det_pos.ne']
  rfl

/-- Every normalized chart at a sufficiently far point of the distinguished end
obeys a common curvature bound relative to an exterior power weight. -/
theorem eventually_normalized_ricci_penalty (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdec : e.HasRequiredDecay data) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (P₁ : M → ℝ)
    (hweight : ∃ L > 0, ∃ rw > 0, ∀ y : SpatialPoint, rw < ‖y‖ →
      L * ‖y‖ ^ (-2 * β) ≤ P₁ (e.chart.symm y)) :
    ∃ rRic > 0, ∃ A ≥ 0, ∀ (c : SmoothCoordinateChart M) (x : SpatialPoint),
      x ∈ c.chart.target → c.chart.symm x ∈ e.outerTail rRic → c.metricInCoordinates data x = 1 →
      |coordinateRicci (c.metricInCoordinates data) x 0 0| ≤ A * P₁ (c.chart.symm x) := by
  obtain ⟨L,hL,rw,hrw,hweight⟩ := hweight
  have he := (rescaled_end_ricci_tendsto_zero e data hdec).norm.eventually_lt_const
    (by simp : ‖(0 : CovariantTensor)‖ < 1)
  obtain ⟨Q,hQ,haway⟩ := mem_cocompact.mp he
  obtain ⟨rk,hrk,hbound⟩ := hQ.isBounded.exists_pos_norm_le
  obtain ⟨ri,hri,hinv⟩ := e.exists_radius_inverseMetric_bound data hdec
  let r := 1 + rw + e.radius + ri + rk
  have hrad := e.radius_pos
  refine ⟨r,by dsimp [r]; linarith,18/L,by positivity,?_⟩
  intro c x hx htail hnormalized
  obtain ⟨y,hy,heq⟩ := htail
  change r < ‖y‖ at hy
  dsimp only [r] at hy
  have hy1 : 1 ≤ ‖y‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hyt : y ∈ e.chart.target := by rw [e.chart_target]; change e.radius < ‖y‖; linarith
  have hnot : y ∉ Q := fun hh => (not_le_of_gt (show rk < ‖y‖ by linarith)) (hbound y hh)
  let K := e.tensorComponents data.ricciTensor
  let B := c.tensorComponents data.ricciTensor
  have hk : ‖y‖^2 * ‖K y‖ ≤ 1 := by
    have ht := haway hnot
    change ‖‖y‖ ^ 2 • K y‖ < 1 at ht
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖y‖)] using ht.le
  have hcomp : B x 0 0 = coordinateRicci (c.metricInCoordinates data) x 0 0 := by
    have h := c.ricciTensor_eq_coordinates data 0 0 hx
    rw [c.coordinateVector_in_chart 0 hx] at h
    exact h
  have hentry : (B x 0 0)^2 ≤ tensorNormSq 1 (B x) := by
    rw [tensorNormSq_one]
    exact (Finset.single_le_sum (fun i _ => sq_nonneg (B x 0 i)) (Finset.mem_univ 0)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B x i j)) (Finset.mem_univ 0))
  have htransfer : tensorNormSq 1 (B x) =
      JSPPenrose.tensorNormSq (e.metricInCoordinates data) K y := by
    calc
      _ = JSPPenrose.tensorNormSq (c.metricInCoordinates data) B x := by
        simp only [JSPPenrose.tensorNormSq,tensorNormSq,hnormalized,inv_one]
      _ = data.intrinsicTensorNormSq data.ricciTensor (c.chart.symm x) :=
        (c.intrinsicTensorNormSq_eq_coordinates data data.ricciTensor hx).symm
      _ = data.intrinsicTensorNormSq data.ricciTensor (e.chart.symm y) := by rw [heq]
      _ = _ := e.intrinsicTensorNormSq_eq_coordinates data data.ricciTensor hyt
  have hraw := norm_tensorNormSq_le (e.metricInCoordinates data) K y
  rw [Real.norm_eq_abs] at hraw
  have hi := pow_le_pow_left₀ (norm_nonneg _) (hinv y (by linarith)) 2
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖K y‖)
  have hs : (B x 0 0)^2 ≤ (18 * ‖K y‖)^2 := by
    rw [htransfer] at hentry
    have h := hentry.trans ((le_abs_self _).trans hraw)
    nlinarith only [h,hh]
  have hcomponent : |B x 0 0| ≤ 18 * ‖K y‖ := by
    simpa only [abs_of_nonneg (show 0 ≤ 18*‖K y‖ by positivity)] using sq_le_sq.mp hs
  have hk' : ‖K y‖ ≤ ‖y‖^(-(2:ℝ)) := by
    rw [Real.rpow_neg hy0.le,Real.rpow_two,← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hy0)).mpr (by rwa [mul_comm])
  have hp : ‖y‖^(-(2:ℝ)) ≤ ‖y‖^(-2*β) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith only [hβ,hβ1])
  rw [← hcomp,← heq]
  calc
    |B x 0 0| ≤ 18 * ‖y‖ ^ (-2 * β) := hcomponent.trans (mul_le_mul_of_nonneg_left (hk'.trans hp) (by norm_num))
    _ = (18/L) * (L * ‖y‖ ^ (-2 * β)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hweight y (by linarith)) (by positivity)

end JSPPenrose.FixedProfileJet
