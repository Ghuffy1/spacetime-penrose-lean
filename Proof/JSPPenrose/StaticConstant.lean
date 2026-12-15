import JSPPenrose.StaticRobinson
import JSPPenrose.ScalarMinimum

/-! Local constancy of the normalized squared gradient and its critical values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M)

omit [T2Space M] in
lemma scalar_open {f : M → ℝ} (hin : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hz : ∀ x, mvfderiv (I := 𝓡∂ 3) f x = 0) (s : Set ℝ) :
    IsOpen (f ⁻¹' s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let c := interiorSmoothCoordinateChart x
  have hcx : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (hin x)
  have hd : DifferentiableOn ℝ (f ∘ c.chart.symm) c.chart.target :=
    fun y hy => ((c.scalar_contDiffAt_of_contMDiffAt_two f hy
      ((hf _).of_le (by simp))).differentiableAt (by decide)).differentiableWithinAt
  have he : c.chart.target.EqOn (fderiv ℝ (f ∘ c.chart.symm)) 0 := by
    intro y hy
    have hm := mvfderiv_comp y ((hf _).mdifferentiableAt (by simp))
      (c.chart_differentiable.mdifferentiableAt_symm hy)
    rw [mvfderiv_eq_fderiv, hz] at hm
    exact hm.trans (by ext; simp)
  have hu := c.chart.open_target.isOpen_inter_preimage_of_fderiv_eq_zero hd he s
  have hct : c.chart x ∈ c.chart.target ∩ (f ∘ c.chart.symm) ⁻¹' s :=
    ⟨c.chart.map_source hcx, by simpa only [mem_preimage, Function.comp_apply,c.chart.left_inv hcx] using hx⟩
  filter_upwards [c.chart.open_source.mem_nhds hcx,
    (c.chart.continuousAt hcx) (hu.mem_nhds hct)] with y hy hz'
  simpa only [mem_preimage, Function.comp_apply, c.chart.left_inv hy] using hz'.2

def weightZ (l : ℝ) : ℝ := 2 / (1-l^2)^4

lemma weightZ_deriv {l : ℝ} (hd : 0 < 1-l^2) :
    HasDerivAt weightZ (16*l / (1-l^2)^5) l := by
  have hs := (hasDerivAt_id' l).pow 2
  have ht := (hasDerivAt_const l (2 : ℝ)).div ((hs.const_sub 1).pow 4) (by dsimp; positivity)
  convert ht using 1
  · rfl
  dsimp
  field_simp [hd.ne']
  ring

lemma Z_eq : P.Z = fun x => (weightZ ∘ P.L) x * P.E x := by
  funext x
  simp only [Z,W,d,s, Function.comp_apply,weightZ]
  ring

variable [SigmaCompactSpace M] {k : ℝ}

lemma E_direction (hk : Endpoints P.region k) (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.E x v =
      -(8 * P.L x / P.d x) * P.E x * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  rw [P.E_deriv, P.hessian hk, P.L_deriv x (P.V x), P.L_deriv x v, P.W_eq,
    P.h.metric.symm x v (P.V x)]
  have he := P.W_eq x
  rw [← he, W]
  ring

lemma Z_zero (hk : Endpoints P.region k) (x : M) : mvfderiv (I := 𝓡∂ 3) P.Z x = 0 := by
  have hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (weightZ ∘ P.L) :=
    show ContMDiff _ _ _ (fun y => (2 : ℝ) / P.d y ^ 4) from
      contMDiff_const.div₀ (P.d_smooth.pow 4) (fun x => pow_ne_zero 4 (P.d_pos x).ne')
  ext v
  rw [P.Z_eq, mvfderiv_fun_mul ((hw x).mdifferentiableAt (by simp))
    ((P.E_smooth x).mdifferentiableAt (by simp))]
  open ContinuousLinearMap in
    simp only [add_apply,smul_apply,zero_apply,smul_eq_mul]
  rw [P.E_direction hk, P.test_deriv (weightZ_deriv (l := P.L x) (P.d_pos x))]
  change 2 / P.d x ^ 4 * _ + P.E x * (16 * P.L x / P.d x ^ 5 * _) = 0
  field_simp [(P.d_pos x).ne']
  ring

lemma Z_open (hk : Endpoints P.region k) (t : Set ℝ) : IsOpen (P.Z ⁻¹' t) :=
  scalar_open P.inside P.Z_smooth (P.Z_zero hk) t

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
