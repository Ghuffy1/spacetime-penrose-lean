import JSPPenrose.AMOuterCoframeClosed

/-! Chartwise smooth closed spatial coframe with Euclidean limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Coframe

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

variable (F : Coframe e d)

open NullAtlas

def assemble : (I → Λ) →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi A)
    map_add' := by intro A B; ext v i; rfl
    map_smul' := by intro r A; ext v i; rfl }

def rows (c : SmoothCoordinateChart X) (y : E) (i : I) : Λ :=
  SmoothFlow.dual c d (F.space i).Y y

lemma chart_eq (hy : y ∈ c.chart.target) : inChart F.alpha c y = assemble (F.rows c y) := by
  ext v i
  change F.alpha _ (c.inverseDifferential y v) i = F.rows c y i v
  rw [F.alpha_apply,rows,dual_at c d _ hy]

lemma rows_regular (hy : y ∈ c.chart.target) : ContDiffAt ℝ ∞ (F.rows c) y :=
  contDiffAt_pi.mpr (fun i => dual_smooth c d (F.space i).shift hy)

lemma chart_rows (hy : y ∈ c.chart.target) :
    inChart F.alpha c =ᶠ[𝓝 y] assemble ∘ F.rows c :=
  by filter_upwards [c.chart.open_target.mem_nhds hy] with z hz using F.chart_eq hz

lemma alpha_regular (c : SmoothCoordinateChart X) (y) (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (inChart F.alpha c) y :=
  (assemble.contDiff.contDiffAt.comp y (F.rows_regular hy)).congr_of_eventuallyEq (F.chart_rows hy)

lemma alpha_symmetric (c : SmoothCoordinateChart X) (y) (hy : y ∈ c.chart.target) (v w : E) :
    D (inChart F.alpha c) y v w = D (inChart F.alpha c) y w v := by
  have hf := (F.rows_regular hy).differentiableAt (by simp)
  rw [(F.chart_rows hy).fderiv_eq,(assemble.hasFDerivAt.comp y hf.hasFDerivAt).fderiv]
  ext i
  have hh := (F.space_axis i).dual_symmetric c y hy v w
  change D (fun z => F.rows c z i) y v w = D (fun z => F.rows c z i) y w v at hh
  rw [fderiv_apply hf i] at hh
  exact hh

lemma alpha_limit (hd : e.HasRequiredDecay d) :
    Tendsto (inChart F.alpha C) 𝓕 (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  let J (i : I) := Develop.euclidean E (spatialDirection i)
  have hr : Tendsto (F.rows C) 𝓕 (𝓝 J) :=
    tendsto_pi_nhds.mpr (fun i => limit_apply (form_rates hd).limit (F.space_axis i).shift)
  have hA : assemble J = ContinuousLinearMap.id ℝ E := by
    ext v i
    change ⟪spatialDirection i,v⟫ = v i
    simp [spatialDirection,EuclideanSpace.inner_single_left]
  have h := (assemble.continuous.tendsto J).comp hr
  rw [hA] at h
  apply h.congr'
  filter_upwards [far_target e] with z hz
  exact (F.chart_eq (c := C) hz).symm

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
