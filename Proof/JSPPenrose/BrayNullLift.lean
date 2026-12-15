import JSPPenrose.BrayNullPrimitive

/-! Local lifts of Euclidean coordinates through the coframe. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

variable {f g : E → X} {U : Set E}

def LiftAt (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint) (f : E → X) (y : E) :=
  MDifferentiableAt Iₑ Iₓ f y ∧
    (α (f y)).comp (mfderiv Iₑ Iₓ f y) = ContinuousLinearMap.id ℝ E

def travel (c : SmoothCoordinateChart X) (p : X) (y : E) : X :=
  c.chart.symm (c.chart p + y)

lemma Adapted.lift (h : Adapted α c) (hy : c.chart p + y ∈ c.chart.target) :
    LiftAt α (travel c p) y := by
  let F := fun v : E => c.chart p + v
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).const_add _
  have hm := hd.differentiableAt.mdifferentiableAt
  have hs : MDifferentiableAt Iₑ Iₓ c.chart.symm (F y) :=
    (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨hs.comp y hm,?_⟩
  change (α (c.chart.symm (F y))).comp (mfderiv Iₑ Iₓ (c.chart.symm ∘ F) y) = _
  rw [← h _ (c.chart.map_target hy),mfderiv_comp y hs hm,mfderiv_eq_fderiv,hd.fderiv]
  exact c.chart_differentiable.comp_symm_deriv hy

lemma LiftAt.chart (hf : LiftAt α f y) (h : Adapted α c) (hy : f y ∈ c.chart.source) :
    HasFDerivAt (c.chart ∘ f) (ContinuousLinearMap.id ℝ E) y := by
  have hc := (c.chart_smooth.contMDiffAt
    (c.chart.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hh := (mdifferentiableAt_iff_differentiableAt.mp (hc.comp y hf.1)).hasFDerivAt
  have hm := mfderiv_comp y hc hf.1
  rw [mfderiv_eq_fderiv,h _ hy,hf.2] at hm
  have he : fderiv ℝ (c.chart ∘ f) y = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hm v
  rwa [he] at hh

lemma same_near (h : Adapted α c) (ho : IsOpen U)
    (hf : ∀ y ∈ U, LiftAt α f y ∧ f y ∈ c.chart.source)
    (hg : ∀ y ∈ U, LiftAt α g y) (hy : y ∈ U) (he : f y = g y) :
    ∀ᶠ z in 𝓝 y, f z = g z := by
  have hm : g y ∈ c.chart.source := he ▸ (hf y hy).2
  have hs := (hg y hy).1.continuousAt.preimage_mem_nhds (c.chart.open_source.mem_nhds hm)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hy) hs)
  have h₁ (z) (hz : z ∈ ball y r) :=
    (hf z (hb hz).1).1.chart h (hf z (hb hz).1).2
  have h₂ (z) (hz : z ∈ ball y r) := (hg z (hb hz).1).chart h (hb hz).2
  have hh := isOpen_ball.eqOn_of_fderiv_eq (convex_ball y r).isPreconnected
    (fun z hz => (h₁ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h₂ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h₁ z hz).fderiv.trans (h₂ z hz).fderiv.symm)
    (mem_ball_self hr) (congrArg c.chart he)
  filter_upwards [ball_mem_nhds y hr] with z hz
  exact c.chart.injOn (hf z (hb hz).1).2 (hb hz).2 (hh hz)

lemma unique [T2Space X] (h : Adapted α c) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ y ∈ U, LiftAt α f y ∧ f y ∈ c.chart.source)
    (hg : ∀ y ∈ U, LiftAt α g y) (hy : y ∈ U) (he : f y = g y) :
    EqOn f g U := by
  intro z hz
  suffices f y = g y ↔ f z = g z from this.mp he
  refine hc.induction₂ (fun v w => f v = g v ↔ f w = g w) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hy hz
  intro v hv
  apply Eventually.filter_mono nhdsWithin_le_nhds
  by_cases h₀ : f v = g v
  · exact (same_near h ho hf hg hv h₀).mono fun _ hz' => iff_of_true h₀ hz'
  obtain ⟨S,T,hS,hT,hd⟩ := t2_separation_nhds h₀
  filter_upwards [(hf v hv).1.1.continuousAt.preimage_mem_nhds hS,
    (hg v hv).1.continuousAt.preimage_mem_nhds hT] with w hw hw'
  exact iff_of_false h₀ fun h' => disjoint_left.mp hd hw (h'.symm ▸ (show g w ∈ T from hw'))

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

