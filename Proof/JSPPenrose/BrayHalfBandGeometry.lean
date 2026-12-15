import JSPPenrose.BrayHalfChartScalar

/-! Uniform metric comparisons on every sufficiently Euclidean annulus. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfBandGeometryMeas : MeasurableSpace M := borel M
local instance BrayHalfBandGeometryBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

open InnerProductSpace

structure ComparableAt (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) : Prop where
  lower : 1/2 ≤ c.volumeDensity D x
  upper : c.volumeDensity D x ≤ 2
  inverse : dev D c x ≤ 1/2

theorem small_comparison :
    ∃ ε > (0:ℝ), ∀ A : CovariantTensor, ‖A-1‖ ≤ ε →
      1/2 ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2 ∧ ‖Elliptic.matrixCLM A⁻¹ - 1‖ ≤ 1/2 := by
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1:CovariantTensor).det) := by
    rw [Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hit := (continuousAt_matrix_inv (1:CovariantTensor) hi).tendsto
  have hc : Continuous Elliptic.matrixCLM :=
    (Matrix.toEuclideanCLM (n:=SpatialIndex) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hh : Tendsto (fun A : CovariantTensor => Elliptic.matrixCLM A⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one,Elliptic.matrixCLM,map_one] using
      (hc.tendsto _).comp hit
  have h := Metric.tendsto_nhds_nhds.mp hh (1/2) (by norm_num)
  obtain ⟨δ,hδ,hd⟩ := h
  refine ⟨min (1/100) (δ/2),by positivity,fun A hA => ?_⟩
  have hv := density_bounds hA (min_le_left _ _)
  refine ⟨hv.2.1,hv.2.2.1,?_⟩
  have hδ' : dist A 1 < δ := by
    rw [dist_eq_norm]
    exact hA.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  simpa only [dist_eq_norm] using (hd hδ').le

theorem comparable_threshold :
    ∃ ε > (0:ℝ), ∀ (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint),
      ‖c.metricInCoordinates D x - 1‖ ≤ ε → ComparableAt D c x := by
  obtain ⟨ε,hε,h⟩ := small_comparison
  refine ⟨ε,hε,fun D c x hx => ?_⟩
  obtain ⟨a,b,d⟩ := h _ hx
  exact ⟨a,b,d⟩

theorem ComparableAt.speed (h : ComparableAt D c x) (hx : x ∈ c.chart.target)
    (hf : OnTail c a f F) (ha : a < ‖x‖) :
    ‖fderiv ℝ F x‖^2 ≤ 4*(c.volumeDensity D x * Diffuse.speed D f (c.chart.symm x)^2) ∧
      c.volumeDensity D x * Diffuse.speed D f (c.chart.symm x)^2 ≤ 3*‖fderiv ℝ F x‖^2 := by
  obtain ⟨hl,hu⟩ := speed_distortion D hx (hf.smooth.mdifferentiable (by simp) _)
  rw [(hf.germ ha).fderiv_eq] at hl hu
  constructor
  · linarith [mul_le_mul_of_nonneg_right h.inverse (sq_nonneg ‖fderiv ℝ F x‖),
      mul_le_mul_of_nonneg_right h.lower (sq_nonneg (Diffuse.speed D f (c.chart.symm x)))]
  linarith [mul_le_mul_of_nonneg_right h.inverse (sq_nonneg ‖fderiv ℝ F x‖),
    mul_le_mul_of_nonneg_right h.upper (sq_nonneg (Diffuse.speed D f (c.chart.symm x)))]

theorem Tail.band_integrable (he : Tail U c a) (D : SmoothInitialData M)
    (hr : a < r) (R : ℝ) (hf : Continuous f) :
    IntegrableOn (fun x => c.volumeDensity D x * f (c.chart.symm x)) (band r R) := by
  have hb : {x : SpatialPoint | r ≤ ‖x‖ ∧ ‖x‖ ≤ R} ⊆ c.chart.target :=
    fun _ hx => he.target _ (hr.trans_le hx.1)
  have hc := (c.volumeDensity_continuousOn D).mul (hf.comp_continuousOn c.chart.continuousOn_symm)
  exact ((hc.mono hb).integrableOn_compact (isCompact_norm_band r R)).mono_set
    fun _ hx => ⟨hx.1.le,hx.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
