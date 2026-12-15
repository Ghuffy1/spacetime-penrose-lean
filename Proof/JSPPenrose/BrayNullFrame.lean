import JSPPenrose.BrayNullNormalize

/-! Pointwise orthonormal completion in the three-dimensional spatial metric. -/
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

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

variable {a z : SpatialTangent x}

structure Frame (d : SmoothInitialData X) {x : X} (a v b : SpatialTangent x) : Prop where
  aa : d.metric.inner x a a = 1
  vv : d.metric.inner x v v = 1
  bb : d.metric.inner x b b = 1
  av : d.metric.inner x a v = 0
  ab : d.metric.inner x a b = 0
  vb : d.metric.inner x v b = 0

lemma Frame.swap (F : Frame d a v b) : Frame d a b v :=
  ⟨F.aa,F.bb,F.vv,F.ab,F.av,(d.metric.symm x b v).trans F.vb⟩

lemma scale_nonzero (d : SmoothInitialData X) (hz : z ≠ 0) :
    ∃ (c : ℝ) (v : SpatialTangent x), 0 < c ∧ z = c • v ∧ d.metric.inner x v v = 1 := by
  let c := Real.sqrt (d.metric.inner x z z)
  let u := c⁻¹ • z
  have hp : 0 < c := Real.sqrt_pos.mpr (d.metric.pos _ _ hz)
  have he : z = c • u := (smul_inv_smul₀ hp.ne' _).symm
  refine ⟨c,u,hp,he,?_⟩
  have h : c^2 = d.metric.inner x z z := Real.sq_sqrt (inner_nonneg _ _ _)
  rw [he] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ (sq_pos_of_pos hp).ne'
  linarith only [h]

lemma complete (ha : 𝑔 a a = 1) (hv : 𝑔 v v = 1) (ho : 𝑔 a v = 0) :
    ∃ b, Frame d a v b := by
  let L := (𝑔 a).toLinearMap.prod (𝑔 v).toLinearMap
  have hm : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (SpatialTangent x) := by
    change Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ SpatialPoint
    simp [SpatialPoint,Module.finrank_prod]
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hm)
  obtain ⟨c,b,hc,rfl,hb⟩ := scale_nonzero d hn
  have h : (𝑔 a (c • b),𝑔 v (c • b)) = (0,0) := LinearMap.mem_ker.mp hz
  simp only [Prod.mk.injEq,map_smul,smul_eq_mul,mul_eq_zero,hc.ne',false_or] at h
  exact ⟨b,ha,hv,hb,ho,h.1,h.2⟩

lemma Frame.basis (F : Frame d a v b) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∃ e : OrthonormalBasis (Fin 3) ℝ (SpatialTangent x), e 0 = a ∧ e 1 = v ∧ e 2 = b := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let Z : Fin 3 → SpatialTangent x := ![a,v,b]
  have ho : Orthonormal ℝ Z := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change 𝑔 (Z i) (Z j) = _
    fin_cases i <;> fin_cases j <;>
      simp [Z,F.aa,F.vv,F.bb,F.av,F.ab,F.vb,(d.metric.symm x v a).trans F.av,
        (d.metric.symm x b a).trans F.ab,(d.metric.symm x b v).trans F.vb]
  have hr : Fintype.card (Fin 3) = Module.finrank ℝ (SpatialTangent x) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ SpatialPoint
    simp [SpatialPoint]
  let e := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank hr).ge
  have he : (e : Fin 3 → _) = Z := OrthonormalBasis.coe_mk ho _
  refine ⟨e,?_⟩
  rw [he]
  exact ⟨rfl,rfl,rfl⟩

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

