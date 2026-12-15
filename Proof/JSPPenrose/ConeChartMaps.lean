import JSPPenrose.ConeAsymptotic
import JSPPenrose.DevelopLinearBounds

/-! The differential of a dilated end map preserves the source metric exactly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

variable {i : Index M}

def raw (i : Index M) : SpatialPoint → SpatialPoint := J.chart.chart ∘ D.family i ∘ c.chart.symm
def rescale (i : Index M) : SpatialPoint → SpatialPoint := J.point i ∘ c.chart.symm
def target (i : Index M) := form J.chart D.g ∘ J.raw c i

def Ready (i : Index M) (x : SpatialPoint) : Prop :=
  x ∈ c.chart.target ∧ D.Scales (D.family i) (time i) (c.chart.symm x) ∧
    D.family i (c.chart.symm x) ∈ J.chart.chart.source

lemma ready_near (hy : y ∈ c.chart.target) :
    ∀ᶠ z in (atTop : Filter (Index M)) ×ˢ 𝓝 y, J.Ready c z.1 z.2 := by
  have h : Tendsto (fun z : Index M × SpatialPoint => (z.1,c.chart.symm z.2))
      (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (c.chart.symm y)) :=
    tendsto_fst.prodMk ((c.chart.continuousAt_symm hy).tendsto.comp tendsto_snd)
  exact (tendsto_snd.eventually (c.chart.open_target.eventually_mem hy)).and
    (h.eventually (J.valid _))

lemma raw_smooth (h : J.Ready c i y) : ContDiffAt ℝ ∞ (J.raw c i) y := by
  have ha := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds h.1)
  have hb := J.chart.chart_smooth.contMDiffAt (J.chart.chart.open_source.mem_nhds h.2.2)
  exact contMDiffAt_iff_contDiffAt.mp (hb.comp y (h.2.1.1.comp y ha))

lemma raw_diff (h : J.Ready c i y) (v : SpatialPoint) :
    fderiv ℝ (J.raw c i) y v =
      push J.chart _ (mfderiv (𝓡∂ 3) (𝓡∂ 3) (D.family i) (c.chart.symm y)
        (c.inverseDifferential y v)) := by
  have ha := c.chart_differentiable.mdifferentiableAt_symm h.1
  have hb := J.chart.chart_differentiable.mdifferentiableAt h.2.2
  have hf := h.2.1.1.mdifferentiableAt (by simp)
  have hq := mfderiv_comp y hb (hf.comp y ha)
  rw [mfderiv_eq_fderiv,mfderiv_comp y hf ha] at hq
  exact DFunLike.congr_fun hq v

lemma rescale_smooth (h : J.Ready c i y) : ContDiffAt ℝ ∞ (J.rescale c i) y :=
  (contDiffAt_const (c := (growth i)⁻¹)).smul (J.raw_smooth c h)

lemma rescale_diff (h : J.Ready c i y) :
    fderiv ℝ (J.rescale c i) y = (growth i)⁻¹ • fderiv ℝ (J.raw c i) y :=
  (((J.raw_smooth c h).differentiableAt (by simp)).hasFDerivAt.const_smul (growth i)⁻¹).fderiv

theorem preserves (h : J.Ready c i y) :
    Develop.Preserves (form c D.g y) (J.target c i y) (fderiv ℝ (J.rescale c i) y) := by
  intro v w
  rw [J.rescale_diff c h,smul_apply,smul_apply,
    J.raw_diff c h,J.raw_diff c h,map_smul,map_smul,smul_apply]
  simp only [target,raw,Function.comp_apply,smul_eq_mul]
  rw [push_metric _ _ h.2.2,h.2.1.2.2,form_at,two_mul,Real.exp_add]
  unfold growth
  have ht := Real.exp_pos (time i)
  field_simp

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
