import JSPPenrose.BrayHalfFactor

/-! Replacing the superharmonic factor by one near infinity. -/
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

local instance BrayHalfFactorTrimMeas : MeasurableSpace M := borel M
local instance BrayHalfFactorTrimBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


def stop (t s : ℝ) : ℝ := 1 + approximation t t (s-1)
def weight (t s : ℝ) : ℝ := slope t t (s-1)

theorem stop_smooth (t : ℝ) : ContDiff ℝ ∞ (stop t) :=
  contDiff_const.add ((approximation_contDiff t t).comp (contDiff_id.sub contDiff_const))

theorem stop_deriv (t : ℝ) : deriv (stop t) = weight t := by
  ext s
  have he := (approximation_hasDerivAt t t (s-1)).comp s ((hasDerivAt_id' s).sub_const 1)
  have he' := (he.const_add 1).deriv
  rw [mul_one] at he'
  exact he'

theorem weight_bounds (t s : ℝ) : weight t s ∈ Icc (0:ℝ) 1 :=
  ⟨slope_nonneg _ _ _,slope_le_one _ _ _⟩

theorem stop_bounds (ht : 0 < t) {s : ℝ} (hs : 1 ≤ s) : stop t s ∈ Icc (1:ℝ) s := by
  refine ⟨le_add_of_nonneg_right (approximation_nonneg ht _),?_⟩
  have he := (approximation_le_positivePart (level:=t) ht (s-1)).trans
    (max_le (sub_le_self _ ht.le) (sub_nonneg.mpr hs))
  unfold stop
  linarith only [he]

omit [T2Space M] in
theorem SuperharmonicFactor.datum (h : SuperharmonicFactor D Ω U)
    (hw : Datum Ω w) (ht : 0 < t) : Datum Ω (fun x => stop t (U x) * w x) := by
  obtain ⟨K,hK,h₁⟩ := h.limit t ht
  obtain ⟨L,hL,h₂⟩ := hw.tail
  refine ⟨((stop_smooth t).contMDiff.comp h.smooth).mul hw.smooth,
    tsupport_mul_subset_right.trans hw.inside,K ∪ L,hK.union hL,fun x hx hn => ?_⟩
  have he : U x - 1 ≤ t := by linarith only [h₁ _ hx (fun h => hn (.inl h))]
  rw [stop,approximation_zero_of_le ht he,add_zero,h₂ _ hx (fun h => hn (.inr h)),one_mul]

omit [T2Space M] in
theorem pair_mul (D : SmoothInitialData M) (f : M → ℝ)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hh : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ h) (x : M) :
    pairing D f (fun y => g y * h y) x = g x * pairing D f h x + h x * pairing D f g x := by
  unfold pairing
  rw [mvfderiv_fun_mul (hg.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]

theorem pair_stop (D : SmoothInitialData M) (f : M → ℝ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (t : ℝ) (x : M) :
    pairing D f (fun y => stop t (U y)) x = weight t (U x) * pairing D f U x := by
  rw [← stop_deriv]
  exact pairing_comp D f hu (stop_smooth t) x

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

