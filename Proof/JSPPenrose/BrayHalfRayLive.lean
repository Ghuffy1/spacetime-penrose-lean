import JSPPenrose.BrayHalfRay
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRayLiveMeas : MeasurableSpace M := borel M
local instance BrayHalfRayLiveBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRayLiveDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRayLiveDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

variable {A} [T2Space M]


omit [T2Space M] in
theorem smaller_side (hp : p ∈ sideRegion c T T s) (hs : p ∈ c.chart.source)
    (ht : 0 < a) (ht' : a < 1) (hh : a • c.chart p ∈ c.chart.target) :
    c.chart.symm (a • c.chart p) ∈ sideRegion c T T s := by
  cases s
  · intro _ i
    rw [c.chart.right_inv hh,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht'.le) (hp hs i)
  intro _
  rw [c.chart.right_inv hh,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht'.le) (hp hs)

theorem kinetic_live (he : Tail U c R) (hr : R < r) (ht : r < T)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hp : p ∈ U ∩ sideRegion c T T s) (hfp : f p ≠ 0)
    (hc : ∀ p ∈ U \ chartOuterTail c r, f p = 0) :
    0 < kinetic data (chartOuterTail c r ∩ sideRegion c T T s) f := by
  by_contra! hn
  have hh := le_antisymm hn (kinetic_nn _ _ _)
  have hv : p ∈ chartOuterTail c r := by
    by_contra hy
    exact hfp (hc _ ⟨hp.1,hy⟩)
  have h₀ := hr.trans ht
  have hi : IntegrableOn (fun x => speed data f x ^ 2) (U ∩ sideRegion c T T s) data.volume := by
    cases s
    · exact Cylindrical.integrable_cube data he (speed_sq_continuous data hf) (he.positive.trans h₀)
    exact Cylindrical.integrable_ball data he (speed_sq_continuous data hf) T
  have hq (x : M) := stationary (p:=x) hf ((tail_open c r).inter (he.open_region h₀ h₀ s))
    (hi.mono_set (fun _ hx => ⟨(he.mono hr.le).inside hx.1,hx.2⟩)) hh
  apply hfp
  apply inward he hr hv hf hc
  intro t ht₁ ht₂ htx
  have hx := he.target _ (hr.trans htx)
  apply hq
  refine ⟨⟨c.chart.map_target hx,?_⟩,smaller_side hp.2 hv.1 ht₁ ht₂ hx⟩
  change r < ‖c.chart (c.chart.symm (t • c.chart p))‖
  rwa [c.chart.right_inv hx]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
