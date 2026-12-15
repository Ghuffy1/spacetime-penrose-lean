import JSPPenrose.UniformResponse
import JSPPenrose.CutJetLimit

/-! One positive constant scale suffices for a bounded family, so the original unscaled solutions have common jets on the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance UnscaledResponseJetMeas : MeasurableSpace M := borel M
local instance UnscaledResponseJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

omit [T2Space M] in
theorem CommonJetAt.mul {ι : Type*} {D : Set M} {F : ι → M → ℝ} {p : M}
    (jets : CommonJetAt D F p) (c : ℝ) : CommonJetAt D (fun i x => c * F i x) p := by
  obtain ⟨e,src,R,hR,α,hα,K,hK,germs⟩ := jets
  refine ⟨e,src,R,hR,α,hα,|c| * K,by positivity,?_⟩
  intro i
  obtain ⟨w,reg,agree,osc⟩ := germs i
  refine ⟨fun x => c*w x,contDiffOn_const.mul reg,?_,?_⟩
  · intro q hq
    exact congrArg (fun z => c*z) (agree hq)
  intro x hx y hy
  have diff (z : SpatialPoint) (hz : z ∈ ball (e.chart p) R) :=
    (reg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  rw [fderiv_const_mul (diff y hy),fderiv_const_mul (diff x hx),← smul_sub,norm_smul,
    Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (osc x hx y hy) (abs_nonneg _)

variable [ConnectedSpace M]

theorem response_family_jet {ι : Type*} (s : ι → ℝ) (Z : ι → A.Input)
    (path : ∀ i, s i ∈ Icc (0:ℝ) 4) {B : ℝ} (hb : 0 ≤ B) (bound : ∀ i, ‖Z i‖ ≤ B)
    (p : M) (hp : p ∈ A.cut) :
    CommonJetAt A.cut (fun i => (A.nextField (s i) (Z i)).val.val) p := by
  obtain ⟨K,hK,bd⟩ := A.response_uniform_C1 B hb
  let c := 1+K
  have hc : 0 < c := by unfold c;positivity
  have h1 : |c⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hc)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right hK.le)
  have h (i : ι) : ‖c⁻¹ • A.nextField (s i) (Z i)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one]
    exact (bd _ (path i) _ (bound i)).trans (le_add_of_nonneg_left zero_le_one)
  let I (i : ι) : A.ScaledInput B := ⟨s i,Z i,c⁻¹,path i,bound i,h1,h i⟩
  have eq : (fun i x => c * (I i).val x) = (fun i => (A.nextField (s i) (Z i)).val.val) := by
    funext i x
    change c * (c⁻¹ * (A.nextField (s i) (Z i)).val.val x) = _
    rw [mul_inv_cancel_left₀ hc.ne']
  rw [← eq]
  exact ((A.scaled_family_jet B hb p hp).reindex I).mul c

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
