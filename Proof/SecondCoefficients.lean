module
public import SecondPhysicalSource
public import JSPPenrose.PhysicalEllipticity
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart GradientPhase
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def fluxVector (v : CartesianPoint) : SpatialPoint := ∑ i : SpatialIndex, v i • spatialDirection i

theorem fluxVector_apply (v : CartesianPoint) (k : SpatialIndex) : fluxVector v k=v k := by
  fin_cases k <;> simp [fluxVector,Fin.sum_univ_three,spatialDirection]

def originalSecondCoefficient (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale : ℝ) (hs : 0<scale) (f Z : SpatialPoint → ℝ) (x : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  let g := c.metricInCoordinates data
  (8*conformalWeight (g x)⁻¹ scale hs (joinChartJet g f Z x)) • chartDeficitPrincipal c data scale hs f Z x

def originalSecondDrift (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale s : ℝ) (hs : 0<scale) (f Z : SpatialPoint → ℝ) (K : TensorField) (x : SpatialPoint) : SpatialPoint :=
  let g := c.metricInCoordinates data
  c.volumeDensity data x • fluxVector (vectorLoad (g x)⁻¹ (K x) scale hs s (joinChartJet g f Z x))

private abbrev FirstPoint := CovariantTensor × CovariantTensor × ℝ × CartesianPoint × ℝ

set_option maxHeartbeats 1600000 in
private theorem uniform_second_weight_and_vector (scale B : ℝ) (hs : 0<scale) (hB : 0≤B) :
    ∃ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (G K : CovariantTensor) (s : ℝ) (j : Input),
    ‖G‖≤B → ‖K‖≤B → |j.1|≤B → ‖j.2.2.1‖≤B → |s|≤B →
    m≤conformalWeight G scale hs j ∧ conformalWeight G scale hs j≤C ∧ ‖fluxVector (vectorLoad G K scale hs s j)‖≤C := by
  let j0 : FirstPoint → Input := fun x => (x.2.2.1,0,x.2.2.2.1,0)
  let w : FirstPoint → ℝ := fun x => conformalWeight x.1 scale hs (j0 x)
  let d : FirstPoint → CartesianPoint := fun x => vectorLoad x.1 x.2.1 scale hs x.2.2.2.2 (j0 x)
  have hj : Continuous j0 := continuous_snd.snd.fst.prodMk (continuous_const.prodMk
    (continuous_snd.snd.snd.fst.prodMk continuous_const))
  have hw : Continuous w := (continuous_scalar_fields _ _ scale hs continuous_fst hj).2.2.2.1
  have hd : Continuous d := (continuous_vector_tensor_fields (fun _ => 0) _ _ _ scale hs _
    continuous_const continuous_fst continuous_snd.fst hj continuous_snd.snd.snd.snd).2.2.2.2.2.1
  have hv : Continuous (fun x => fluxVector (d x)) := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hd).smul continuous_const
  have hwpos (x) : 0<w x := mul_pos (mul_pos (Real.exp_pos _) (CoupledWarp.profileLapse_pos _ _))
    (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  let S := closedBall (0:FirstPoint) B
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨xmin,_,hmin⟩ := hS.exists_isMinOn (nonempty_closedBall.mpr hB) hw.continuousOn
  obtain ⟨u,hu⟩ := hS.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨v,hv'⟩ := hS.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨w xmin,hwpos _,max 0 (max u v),le_max_left _ _,?_⟩
  intro G K s j hG hK hz hf hS'
  let x : FirstPoint := (G,K,j.1,j.2.2.1,s)
  have hx : x∈S := by
    change _∈closedBall 0 B
    rw [mem_closedBall,dist_zero_right]
    simpa only [x,Prod.norm_mk,max_le_iff,Real.norm_eq_abs] using And.intro hG ⟨hK,hz,hf,hS'⟩
  change w xmin≤w x ∧ w x≤max 0 (max u v) ∧ ‖fluxVector (d x)‖≤max 0 (max u v)
  exact ⟨hmin hx,((le_abs_self (w x)).trans (hu x hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hv' x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The second scalar equation has a uniformly bounded positive principal
and a bounded drift, independently of the gradient of the second field. -/
theorem uniform_original_second_coefficients (scale floor ceiling ν B : ℝ) (hs : 0<scale) (hν : 0<ν) (hB : 0≤B) :
    ∃ κ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (f Z : SpatialPoint → ℝ) (K : TensorField) (s : ℝ) (x : SpatialPoint), x∈c.chart.target →
      let g := c.metricInCoordinates data
      ‖Elliptic.matrixCLM (g x)⁻¹-1‖≤1/2 → ν≤c.volumeDensity data x → c.volumeDensity data x≤B →
      floor≤c.profileHeightInChart data scale hs Z f x → Z x≤ceiling →
      ‖(g x)⁻¹‖≤B → ‖K x‖≤B → |Z x|≤B → ‖_root_.gradient f x‖≤B → |s|≤B →
      let A := originalSecondCoefficient c data scale hs f Z x
      ‖A‖≤C ∧ (∀ v, κ*‖v‖^2 ≤ inner ℝ (A v) v) ∧ ‖originalSecondDrift c data scale s hs f Z K x‖≤C := by
  obtain ⟨k,hk,L,hL,ha⟩ := physical_deficit_ellipticity (M:=M) scale floor ceiling ν B hs hν hB
  obtain ⟨m,hm,N,hN,hw⟩ := uniform_second_weight_and_vector scale B hs hB
  let C := max (8*N*L) (B*N)
  refine ⟨8*m*k,by positivity,C,(show 0≤8*N*L by positivity).trans (le_max_left _ _),?_⟩
  intro c data f Z K s x hx g hmet hρ hρ' ht hceil hi hK hz hf hs' A
  let j := joinChartJet g f Z x
  let w := conformalWeight (g x)⁻¹ scale hs j
  let P := chartDeficitPrincipal c data scale hs f Z x
  obtain ⟨hpn,hpc⟩ := ha c data f Z x hx hmet hρ hρ' ht hceil
  obtain ⟨hwm,hwu,hv⟩ := hw (g x)⁻¹ (K x) s j hi hK hz ((partials_sup_le_gradient _ _).trans hf) hs'
  change m≤w at hwm
  change w≤N at hwu
  change ‖(8*w) • P‖≤C ∧ _ ∧ _
  have hwp := hm.trans_le hwm
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hwu (by norm_num)) hpn (norm_nonneg _) (by positivity)).trans (le_max_left _ _)
  · intro v
    change (8*m*k)*‖v‖^2 ≤ inner ℝ (((8*w) • P) v) v
    rw [smul_apply,real_inner_smul_left]
    have hb := mul_le_mul_of_nonneg_left (hpc v) (show 0≤8*w by positivity)
    nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hwm) (mul_nonneg hk.le (sq_nonneg ‖v‖))]
  · change ‖c.volumeDensity data x • _‖≤C
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (c.volumeDensity_pos data hx)]
    exact (mul_le_mul hρ' hv (norm_nonneg _) hB).trans (le_max_right _ _)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.uniform_original_second_coefficients
