import JSPPenrose.BrayHalfSpectralDatum

/-! The normalized superharmonic factor of each finite flow step. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfFactorMeas : MeasurableSpace M := borel M
local instance BrayHalfFactorBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


structure SuperharmonicFactor (D : SmoothInitialData M) (Ω : Set M) (U : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U
  lower : ∀ x, 1 ≤ U x
  sign : ∀ x, D.laplacian U x ≤ 0
  compact : HasCompactSupport (D.laplacian U)
  inside : ∃ K, IsClosed K ∧ K ⊆ Ω ∧ ∀ x ∉ K, ∃ a, U =ᶠ[𝓝 x] fun _ => a
  limit : ∀ δ > (0:ℝ), ∃ K, IsCompact K ∧ ∀ x ∈ closure Ω, x ∉ K → U x < 1 + δ

omit [T2Space M] in
theorem SuperharmonicFactor.positive (h : SuperharmonicFactor D Ω U) (x : M) : 0 < U x :=
  zero_lt_one.trans_le (h.lower x)

def normalizedFactor (a : ℝ) (F : M → ℝ) (x : M) : ℝ := a⁻¹ * factor F x

theorem normalized_smooth (h : Source D Ω c q a F) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (normalizedFactor a F) := contMDiff_const.mul h.factor_smooth

theorem normalized_lap (h : Source D Ω c q a F) :
    D.laplacian (normalizedFactor a F) = fun x => -a⁻¹ * D.laplacian F x := by
  have he : normalizedFactor a F = fun x => a⁻¹ + (-a⁻¹) * F x := by
    ext x
    unfold normalizedFactor factor
    ring
  rw [he]
  exact funext (D.laplacian_affine _ h.smooth _ _)

theorem normalized_charge (h : Source D Ω c q a F) :
    charge D (normalizedFactor a F) = -(charge D F / a) := by
  rw [charge,normalized_lap h,integral_const_mul,charge,div_eq_inv_mul,neg_mul]

theorem normalized_superharmonic (h : Source D Ω c q a F) (ha : 0 < a)
    (he : EndOfHalf Ω c) (hq : 0 < q) :
    SuperharmonicFactor D Ω (normalizedFactor a F) := by
  refine ⟨normalized_smooth h,fun x => (one_le_inv_mul₀ ha).mpr (h.factor_bounds _).1,?_,?_,
    ⟨tsupport F,isClosed_tsupport _,h.inside,?_⟩,?_⟩
  · intro x
    rw [normalized_lap h]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ha.le)) (h.sign x)
  · rw [normalized_lap h]
    exact h.supported.mul_left
  · intro x hx
    refine ⟨a⁻¹,?_⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [normalizedFactor,factor,show F y = 0 from hy]
  intro δ hδ
  have hl : Tendsto (normalizedFactor a F ∘ c.chart.symm) (cocompact SpatialPoint) (𝓝 1) := by
    have ht := ((h.decay.limit hq).const_sub 1).const_mul a⁻¹
    rw [sub_sub_cancel,inv_mul_cancel₀ ha.ne'] at ht
    exact ht
  obtain ⟨K,hK,h₁⟩ := mem_cocompact.mp (hl.eventually_lt_const (lt_add_of_pos_right _ hδ))
  obtain ⟨R,_,hr⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨_,he.compact R,fun x hx hn => ?_⟩
  have ht : x ∈ chartOuterTail c R := by by_contra h; exact hn ⟨hx,h⟩
  have hm : c.chart x ∉ K := fun h => ht.2.not_ge (hr _ h)
  simpa only [comp_apply,c.chart.left_inv ht.1] using
    (show (normalizedFactor a F ∘ c.chart.symm) (c.chart x) < 1+δ from h₁ hm)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

