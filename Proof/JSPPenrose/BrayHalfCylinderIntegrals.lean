import JSPPenrose.BrayHalfCylinderDensity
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

local instance BrayHalfCylinderIntegralsMeas : MeasurableSpace M := borel M
local instance BrayHalfCylinderIntegralsBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfCylinderIntegralsDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfCylinderIntegralsDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

namespace Cylindrical
variable {A} {t : ℝ}


variable [T2Space M]

theorem back_continuous (data : SmoothInitialData M) (he : Tail U c r)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) : Continuous (backDensity data c r g) := by
  have hf := factor_smooth he
  have hl : Continuous (data.laplacian (factor c r)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (data.laplacian_smoothAt (hf.contMDiffAt (x:=p))).continuousAt
  have h₁ := hf.continuous
  have h₂ := hg.continuous
  have h₃ : Continuous (speed data g) := data.defining_gradient_norm_continuous _ hg
  have h₄ := data.scalarCurvature_smooth.continuous
  unfold backDensity
  fun_prop

theorem set_energy_back [SigmaCompactSpace M] (data : SmoothInitialData M)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c r)
    (hW : MeasurableSet W) (g : M → ℝ) :
    setEnergy (data.conformal (factor c r) (factor_smooth he) (factor_pos c he.positive)) W g =
      ∫ x in W, backDensity data c r g x ∂data.volume := by
  rw [setEnergy,← integral_indicator hW,integral_conformal _ _ _ hi,← integral_indicator hW]
  congr 1
  ext x
  by_cases h : x ∈ W
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact density_conformal _ _ _ _ _
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,mul_zero]

theorem integrable_ball (data : SmoothInitialData M) (he : Tail U c r)
    (hf : Continuous f) (T : ℝ) :
    IntegrableOn f (U ∩ ballSide c T) data.volume := by
  apply (data.continuous_integrableOn_compact hf (he.compact T)).mono_set
  exact fun _ hx => ⟨subset_closure hx.1,fun h => (hx.2 h.1).not_ge (le_of_lt h.2)⟩

theorem integrable_cube (data : SmoothInitialData M) (he : Tail U c r)
    (hf : Continuous f) (ht : 0 < T) :
    IntegrableOn f (U ∩ cube c T) data.volume := by
  apply (data.continuous_integrableOn_compact hf (he.compact (3*T))).mono_set
  exact fun _ hx => ⟨subset_closure hx.1,fun h =>
    (show 3*T < ‖c.chart _‖ from h.2).not_ge (cube_bound ht (fun i => (hx.2 h.1 i).le))⟩

omit [T2Space M] in
theorem core_ball (ht : r < T) : U \ chartOuterTail c r ⊆ ballSide c T :=
  fun _ hx hs => (le_of_not_gt (fun hh => hx.2 ⟨hs,hh⟩)).trans_lt ht

omit [T2Space M] in
theorem core_cube (ht : r < T) : U \ chartOuterTail c r ⊆ cube c T := by
  intro p hp hs i
  have hh : |c.chart p i| ≤ ‖c.chart p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c.chart p) i
  exact hh.trans_lt (core_ball ht hp hs)

omit [T2Space M] in
theorem split_region (he : Tail U c r) (hw : U \ chartOuterTail c r ⊆ W) :
    U ∩ W = (U \ chartOuterTail c r) ∪ (chartOuterTail c r ∩ W) := by
  ext p
  constructor
  · intro hp
    by_cases hq : p ∈ chartOuterTail c r
    · exact Or.inr ⟨hq,hp.2⟩
    exact Or.inl ⟨hp.1,hq⟩
  exact fun hp => hp.elim (fun h => ⟨h.1,hw h⟩) (fun h => ⟨he.inside h.1,h.2⟩)

theorem split_integral (he : Tail U c r) (hw : U \ chartOuterTail c r ⊆ W)
    (ho : IsOpen W) (hf : IntegrableOn f (U ∩ W) data.volume) :
    (∫ x in U ∩ W, f x ∂data.volume) =
      (∫ x in U \ chartOuterTail c r, f x ∂data.volume) +
      ∫ x in chartOuterTail c r ∩ W, f x ∂data.volume := by
  have hd : Disjoint (U \ chartOuterTail c r) (chartOuterTail c r ∩ W) :=
    Set.disjoint_left.mpr fun _ h h' => h.2 h'.1
  rw [split_region he hw] at ⊢ hf
  exact setIntegral_union hd ((tail_open c _).inter ho).measurableSet
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)

end Cylindrical

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
