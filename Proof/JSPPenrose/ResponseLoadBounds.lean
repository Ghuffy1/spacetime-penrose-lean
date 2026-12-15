import JSPPenrose.ProfileScalarLoadGrowth
import JSPPenrose.ProfileDriftBound
import JSPPenrose.ScalarWeakPath

/-! Natural growth of the scalar and vector loads of the actual second equation along the bounded path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseLoadBoundsMeas : MeasurableSpace M := borel M
local instance ResponseLoadBoundsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap
variable [ConnectedSpace M]

def responseSource (s : ℝ) (Z : A.Input) : M → ℝ :=
  let P := A.input s (A.scalar s Z).val Z.val.val
  IntrinsicFixedProfileSecondMap.scalarLoad (dataAt data s) P.prescribed P.function P.scale P.hscale P.homotopy P.delta
    P.capillarity P.epsilon P.penaltySize P.sourceWeight P.penaltyZero P.penaltyOne P.penalty

def responseDrift (s : ℝ) (Z : A.Input) : SpatialVectorField M :=
  let P := A.input s (A.scalar s Z).val Z.val.val
  IntrinsicFixedProfileSecondMap.vectorLoad (dataAt data s) P.prescribed P.function P.scale P.hscale P.homotopy

theorem response_load_bounds (B : ℝ) (hb : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ p ∈ interior A.cut,
        |A.responseSource s Z p| ≤ C *
          (1 + data.intrinsicTensorNormSq (data.hessianTensor (A.scalar s Z).val) p) ∧
        data.tangentNorm p (A.responseDrift s Z p) ≤ C := by
  obtain ⟨L,hl,bd⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨T,ht,tensor⟩ := data.exists_compact_tensor_pair_bound A.cut A.compact
  obtain ⟨C,hC,growth⟩ := exists_uniform_scalarLoad_natural_growth (M := M) A.n A.positive
    B L T |A.κ| 1 1 hl.le ht.le (abs_nonneg _) zero_le_one zero_le_one
    A.δ A.τ A.ε A.size A.penalty A.pen
  obtain ⟨D,hD,drift⟩ := exists_uniform_vectorLoad_bound (M := M) A.n A.positive B L T hl.le ht.le
  let K := 1+C*(1+B^2)+D
  have k : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,k,?_⟩
  intro s hs Z hZ p hp
  let F := (A.scalar s Z).val
  let z := Z.val.val
  let d := dataAt data s
  have H : ∀ v w : SpatialTangent p, |d.secondFundamentalForm p v w| ≤
      T * d.tangentNorm p v * d.tangentNorm p w := by
    intro v w
    change |tensorFactor s * data.secondFundamentalForm p v w + 0 * data.metric.inner p v w| ≤
      T * data.tangentNorm p v * data.tangentNorm p w
    rw [zero_mul,add_zero,abs_mul,abs_of_nonneg (tensorFactor_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (tensorFactor_le_one s)).trans
      (tensor p (interior_subset hp) v w)
  have bf := ((A.scalar s Z).norm_le_iff hl.le).mp (bd s Z hZ) p (interior_subset hp)
  have bz := (Z.val.norm_le_iff hb).mp hZ p (interior_subset hp)
  have gf : data.tangentNorm p (data.gradient F p) ≤ L := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut F hp]
    exact bf.2
  have gz : data.tangentNorm p (data.gradient z p) ≤ B := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut z hp]
    exact bz.2
  have rz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 z p :=
    Z.val.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have rf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p :=
    (A.solve_spec s (A.decode Z)).regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  let base := max 1 (max A.r₁ A.r₂)
  let P₀ := twoEndWeight A.c A.b base 4
  let P₁ := twoEndWeight A.c A.b base (2*A.β)
  have pow (q : ℝ) (hq : 0 ≤ q) : |twoEndWeight A.c A.b base q p| ≤ 1 := by
    have h := twoEndWeight_range A.c A.b base q hq p
    rw [abs_of_pos h.1]; exact h.2
  have w₀ : |P₀ p| ≤ 1 := pow 4 (by norm_num)
  have w₁ : |P₁ p| ≤ 1 := pow _ (mul_nonneg (by norm_num) A.hβ.le)
  have w : |A.κ * P₀ p| ≤ |A.κ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) w₀
  have val := growth d z F s (fun x => A.κ*P₀ x) P₀ P₁ p hs.1 hs.2 rz rf bz.1 gf H w w₀ w₁
  constructor
  · refine le_trans val ?_
    let E := data.intrinsicTensorNormSq (data.hessianTensor F) p
    have he : 0 ≤ E := data.intrinsicTensorNormSq_nonneg _ _
    have sq := (sq_le_sq₀ (data.tangentNorm_nonneg _ _) hb).mpr gz
    change C * (1 + data.tangentNorm p (data.gradient z p)^2 + E) ≤ K*(1+E)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right sq 1) E) hC) ?_
    dsimp only [K]
    nlinarith only [he,hD,mul_nonneg hD he,mul_nonneg (mul_nonneg hC (sq_nonneg B)) he]
  · exact (drift d z F s hs.1 p bz.1 gf H).trans
      (show D ≤ K by dsimp only [K]; linarith only [show 0 ≤ C*(1+B^2) by positivity])

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
