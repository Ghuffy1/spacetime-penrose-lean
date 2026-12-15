import JSPPenrose.ScaledNormSmall

/-! An intrinsic C¹ bound for the unscaled second response, uniform on the entire parameter interval and each bounded input set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance UniformResponseMeas : MeasurableSpace M := borel M
local instance UniformResponseBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem response_uniform_C1 (B : ℝ) (hb : 0 ≤ B) :
    ∃ K > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ‖A.nextField s Z‖ ≤ K := by
  obtain ⟨η,hη,small⟩ := A.scaled_norm_small B hb (1/2) (by norm_num)
  refine ⟨1+η⁻¹,by positivity,?_⟩
  intro s hs Z hZ
  by_contra! big
  let X := A.nextField s Z
  have large : 1+η⁻¹ < ‖X‖ := big
  have positive : 0 < 1 + ‖X‖ := by positivity
  have tiny : (1+‖X‖)⁻¹ < η := (inv_lt_comm₀ positive hη).mpr (by linarith)
  have h := small (A.normalizedInput B s hs Z hZ) (by
    change |(1+‖X‖)⁻¹| < η
    rwa [abs_of_pos (inv_pos.mpr positive)])
  change ‖(1+‖X‖)⁻¹ • X‖ ≤ 1/2 at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),
    inv_mul_le_iff₀ positive] at h
  linarith [inv_pos.mpr hη]

theorem uniform_cut_derivatives (B : ℝ) (hb : 0 ≤ B) :
    ∃ K > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ x ∈ A.cut,
        |(A.scalar s Z).val x| ≤ K ∧ data.tangentNorm x ((A.scalar s Z).grad x) ≤ K ∧
        |(A.nextField s Z).val.val x| ≤ K ∧ data.tangentNorm x ((A.nextField s Z).val.grad x) ≤ K := by
  obtain ⟨L,hL,first⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨H,hH,second⟩ := A.response_uniform_C1 B hb
  let K := max L H
  have hK : 0 < K := hL.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro s hs Z hZ x hx
  have m := ((A.scalar s Z).norm_le_iff hK.le).mp ((first s Z hZ).trans (le_max_left L H)) x hx
  have n := ((A.nextField s Z).val.norm_le_iff hK.le).mp
    ((second s hs Z hZ).trans (le_max_right L H)) x hx
  exact ⟨m.1,m.2,n⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
