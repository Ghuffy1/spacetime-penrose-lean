import JSPPenrose.ExhaustionHessianLimit

/-! Intrinsic source of the second equation and a uniform natural growth estimate on compact subsets. -/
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


def bulk (F Z : M → ℝ) : M → ℝ :=
  IntrinsicFixedProfileSecondMap.scalarLoad data Z F P.n P.positive 0 P.δ P.τ P.ε P.size
    P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty

omit [T2Space M] in
theorem bulk_continuousAt (F Z : M → ℝ) {x : M}
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F x)
    (hz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z x) : ContinuousAt (P.bulk F Z) x := by
  obtain ⟨a,b,c,_⟩ := P.weights
  exact scalarLoad_continuousAt_two data Z F P.n P.positive 0 P.δ P.τ P.ε P.size
    P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty hz hf
    a.continuousAt b.continuousAt c.continuousAt P.pen

theorem bulk_continuous (u : P.Solution) :
    ContinuousOn (P.bulk u.F u.Z) (interior (P.cut u.r)) := by
  intro x hx
  have h := mem_interior_iff_mem_nhds.mp hx
  exact (P.bulk_continuousAt u.F u.Z (u.equations.first_regular.contMDiffAt h)
    (u.equations.second_regular.contMDiffAt h)).continuousWithinAt

theorem bulk_chart_growth (e : SmoothCoordinateChart M) {D : Set SpatialPoint}
    (hc : IsCompact D) (ht : D ⊆ e.chart.target) :
    ∃ W > (0:ℝ), ∃ L : ℝ, ∀ u : P.Solution, L ≤ u.r → ∀ x ∈ D,
      |e.weightedSource data (P.bulk u.F u.Z) x| ≤
        W * (1 + weakHessianSquare (classicalSecond (u.F ∘ e.chart.symm)) x) := by
  let K := e.chart.symm '' D
  have hk : IsCompact K := hc.image_of_continuousOn (e.chart.continuousOn_symm.mono ht)
  obtain ⟨B,hB,L,size⟩ := P.uniform_on_compact hk
  obtain ⟨T,hT,tensor⟩ := data.exists_compact_tensor_pair_bound K hk
  let A := max P.κ 1
  have ha : 0 ≤ A := zero_le_one.trans (le_max_right _ _)
  obtain ⟨C,hC,growth⟩ := exists_uniform_scalarLoad_natural_growth (M := M) P.n P.positive B B T
    A A A hB.le hT.le ha ha ha P.δ P.τ P.ε P.size P.penalty P.pen
  obtain ⟨H,hH,conv⟩ := compact_chart_hessian_growth data e hc ht B hB.le
  obtain ⟨V,hV⟩ := hc.exists_bound_of_continuousOn ((e.volumeDensity_continuousOn data).mono ht)
  let D₀ := max 1 V
  have hD : 0 < D₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨D₀*((1+C*(1+B^2))*H),by positivity,L,?_⟩
  intro u hu x hx
  let p := e.chart.symm x
  have hp : p ∈ K := mem_image_of_mem _ hx
  obtain ⟨hit,bd⟩ := size u hu
  obtain ⟨_,bz,gf,gz⟩ := bd _ hp
  have ne := mem_interior_iff_mem_nhds.mp (hit hp)
  have hf := u.equations.first_regular.contMDiffAt ne
  have hz := u.equations.second_regular.contMDiffAt ne
  obtain ⟨a,b,c⟩ := P.uniform_weight_bounds p
  have val := growth data u.Z u.F 0 P.ρ (P.weight 4) (P.weight (2*P.β)) p
    le_rfl (by norm_num) hz hf bz gf (tensor p hp) a b c
  let E := data.intrinsicTensorNormSq (data.hessianTensor u.F) p
  have he : 0 ≤ E := data.intrinsicTensorNormSq_nonneg _ _
  have sq := (sq_le_sq₀ (data.tangentNorm_nonneg _ _) hB.le).mpr gz
  have hval : |P.bulk u.F u.Z p| ≤ (1+C*(1+B^2))*(1+E) := by
    refine val.trans ?_
    change C*(1+data.tangentNorm p (data.gradient u.Z p)^2+E) ≤ _
    nlinarith only [he,mul_le_mul_of_nonneg_left sq hC,
      mul_nonneg (mul_nonneg hC (sq_nonneg B)) he]
  have h := hval.trans (mul_le_mul_of_nonneg_left (conv u.F x hx hf gf) (by positivity))
  have hvol : |e.volumeDensity data x| ≤ D₀ := by
    rw [← Real.norm_eq_abs]
    exact (hV x hx).trans (le_max_right _ _)
  rw [SmoothCoordinateChart.weightedSource,abs_mul]
  exact (mul_le_mul hvol h (abs_nonneg _) hD.le).trans_eq (by ring)

end JSPPenrose.FixedProfileJet.ExhaustionData
