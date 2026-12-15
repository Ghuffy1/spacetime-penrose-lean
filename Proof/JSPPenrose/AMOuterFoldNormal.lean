import JSPPenrose.AMOuterFoldMove

/-! The first vector in a time-first chart is the actual velocity field and all orthogonal mixed coefficients vanish. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.FoldBox

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type v} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {C : OpenPartialHomeomorph (ℝ × S) M} {g : M → ℝ} {D : SmoothInitialData M}
    {f : ℝ → ℝ} {r a s t : ℝ} {p : M} {b z : S} {x y w : SpatialPoint}

open NormalCollarChart
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "P₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "E₃" => 𝓘(ℝ,SpatialPoint)
local notation "V" => SpatialPoint
local notation "e₀" => spatialDirection 0

variable (B : FoldBox D g r C)
include B

theorem time_direction (b : S) (hx : x ∈ (B.localChart b).chart.target) :
    (B.localChart b).inverseDifferential x e₀ =
      normalizedGradient D g ((B.localChart b).chart.symm x) := by
  let c := B.localChart b
  let φ := fun t => setTime t x
  have hp : φ (x 0) = x := by simp [φ,setTime,shift]
  have hd : HasDerivAt φ e₀ (x 0) := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const e₀).const_add x
  have hy : φ (x 0) ∈ c.chart.target := hp.symm ▸ hx
  have hv := (c.chart_differentiable.mdifferentiableAt_symm hy).hasMFDerivAt.comp (x 0)
    hd.hasFDerivAt.hasMFDerivAt
  have ht := B.velocity _ (B.chart_range b hx) ((productChart b).symm x).2
  have hh : c.chart.symm ∘ φ = (fun s => C (s,((productChart b).symm x).2)) :=
    funext (B.inverse_setTime b hx)
  rw [hh] at hv
  have ha := DFunLike.congr_fun (hasMFDerivAt_unique hv ht) 1
  have he : C (x 0,((productChart b).symm x).2) = c.chart.symm x :=
    (B.inverse_setTime b hx _).symm.trans (congrArg _ hp)
  rw [he,hp] at ha
  change c.inverseDifferential x ((1 : ℝ) • e₀) =
    (1:ℝ) • normalizedGradient D g (c.chart.symm x) at ha
  rwa [one_smul,one_smul] at ha

theorem time_covector (hg : ContMDiff I₃ I₁ ∞ g) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (v : V) :
    mvfderiv (I:=I₃) g ((B.localChart b).chart.symm x)
      ((B.localChart b).inverseDifferential x v) = v 0 := by
  let c := B.localChart b
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜:=ℝ) (0:SpatialIndex)
  have he : g ∘ c.chart.symm =ᶠ[𝓝 x] L :=
    (c.chart.open_target.eventually_mem hx).mono fun _ h => B.chart_time b h
  have hh := mvfderiv_comp x (hg.mdifferentiable (by simp) _)
    (c.chart_differentiable.mdifferentiableAt_symm hx)
  rw [mvfderiv_eq_fderiv,he.fderiv_eq,L.hasFDerivAt.fderiv] at hh
  exact (DFunLike.congr_fun hh v).symm

open Robinson.SmoothFlow

theorem normal_inner (hg : ContMDiff I₃ I₁ ∞ g) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (v : V) :
    form (B.localChart b) D x e₀ v =
      (D.tangentNorm ((B.localChart b).chart.symm x)
        (D.gradient g ((B.localChart b).chart.symm x)) ^ 2)⁻¹ * v 0 := by
  rw [form_at,B.time_direction b hx,normalizedGradient,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,D.gradient_pairing,B.time_covector hg b hx]

theorem orthogonal (hg : ContMDiff I₃ I₁ ∞ g) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (j : SpatialIndex) (hj : j ≠ 0) :
    (B.localChart b).metricInCoordinates D x 0 j = 0 := by
  rw [SmoothCoordinateChart.metricInCoordinates,← form_at,B.normal_inner hg b hx]
  simp [spatialDirection, hj, Ne.symm hj]

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
