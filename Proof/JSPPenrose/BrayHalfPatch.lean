import JSPPenrose.BrayHalfLocalize
import JSPPenrose.CoordinateRepresentativeNeighborhood

/-! A smooth local distributional limit on the entire open exterior. -/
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

local instance BrayHalfPatchMeas : MeasurableSpace M := borel M
local instance BrayHalfPatchBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


def WeakOn (D : SmoothInitialData M) (W : Set M) (u : ℕ → M → ℝ) (g : M → ℝ) : Prop :=
  ∀ w : M → ℝ, Test W w →
    Tendsto (fun i => ∫ x, w x * u i x ∂D.volume) seqLim (𝓝 (∫ x, w x * g x ∂D.volume))

theorem weak_on (D : SmoothInitialData M) (ha : IsCompact (closure A)) (hf : Test A f)
    (hu : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (u i))
    {z : IntrinsicH1 D A ha}
    (hz : ∀ ℓ : IntrinsicH1 D A ha →L[ℝ] ℝ,
      Tendsto (fun i => ℓ (localGenerator D ha hf (hu i))) seqLim (𝓝 (ℓ z)))
    (hone : ∀ x ∈ W, f x = 1) (ho : IsOpen W)
    (hg : g =ᵐ[D.volume.restrict W] (IntrinsicH1.valueMap D ha z : M → ℝ)) :
    WeakOn D W u g := by
  intro w hw
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hw' : MemLp w 2 D.volume := hw.smooth.continuous.memLp_of_hasCompactSupport hw.compact
  let v := hw'.toLp w
  let ℓ : IntrinsicH1 D A ha →L[ℝ] ℝ := (innerSL ℝ v).comp (IntrinsicH1.valueMap D ha)
  have he (i) : ℓ (localGenerator D ha hf (hu i)) = ∫ x, w x * u i x ∂D.volume := by
    change ⟪v,IntrinsicH1.valueMap D ha (localGenerator D ha hf (hu i))⟫ = _
    rw [IntrinsicH1.valueMap_coe,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw'.coeFn_toLp,EnergyGenerator.valueLp_ae D ha (localGenerator D ha hf (hu i))]
      with x hx hx'
    rw [Real.inner_apply,hx,hx']
    change w x * (f x * u i x) = _
    by_cases hs : x ∈ tsupport w
    · rw [hone _ (hw.inside hs),one_mul]
    rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,zero_mul]
  have he' : ℓ z = ∫ x, w x * g x ∂D.volume := by
    change ⟪v,IntrinsicH1.valueMap D ha z⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw'.coeFn_toLp,(ae_restrict_iff' ho.measurableSet).mp hg] with x hx hx'
    rw [Real.inner_apply,hx]
    by_cases hs : x ∈ tsupport w
    · rw [hx' (hw.inside hs)]
    rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,zero_mul]
  have hh := hz ℓ
  simp_rw [he,he'] at hh
  exact hh

theorem Minimizing.patch [SigmaCompactSpace M] (hu : Minimizing D W u)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hp : p ∈ W) :
    ∃ B : Set M, IsOpen B ∧ p ∈ B ∧ B ⊆ W ∧ ∃ g : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g B ∧ WeakOn D B u g := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,hpK,hKW⟩ := exists_compact_subset hu.openSet hp
  obtain ⟨η,hη,hb,hηK,h1⟩ := bump hK hpK
  have hk : IsCompact (closure K) := hK.closure
  have ht : Test K η := ⟨hη,hηK,hK.of_isClosed_subset (isClosed_tsupport _) hηK⟩
  obtain ⟨z,hz⟩ := hu.weak hk ht hb
  obtain ⟨V,hV,hopen,hpV⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 p, η x = 1 from h1).and (eventually_mem_set.mpr
      (mem_interior_iff_mem_nhds.mp hpK)))
  have hVK : V ⊆ K := fun _ hx => (hV hx).2
  have hone (x : M) (hx : x ∈ V) : η =ᶠ[𝓝 x] fun _ => 1 :=
    (hopen.eventually_mem hx).mono fun _ hy => (hV hy).1
  have he := hu.local_equation hk ht (hVK.trans hKW) hone hz
  let chart := interiorSmoothCoordinateChart p
  obtain ⟨r,hr,_,hin,f,hf,hrep⟩ := local_equation_smooth D hopen hk hVK p hpV (hi p) z he
  obtain ⟨B,hB,hpB,hBV,hs,_,ha⟩ :=
    chart.exists_intrinsic_neighborhood_of_coordinate_representative D (fun x _ => hi x)
      isOpen_ball (domain:=V) (fun _ hx => hin _ (ball_subset_closedBall hx))
      (mem_interiorSmoothCoordinateChart_source (hi p)) (mem_ball_self hr)
      ∞ le_rfl _ _ hf hrep
  refine ⟨B,hB,hpB,hBV.trans (hVK.trans hKW),_,hs,?_⟩
  exact weak_on D hk ht (fun i => (hu.datum i).smooth) hz
    (fun _ hx => (hone _ (hBV hx)).eq_of_nhds) hB ha

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

