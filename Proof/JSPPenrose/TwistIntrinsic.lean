import JSPPenrose.TwistZeroLapse
import JSPPenrose.TwistOriginalTails

/-! Original-data twist vanishing from the stationary equations, end decay and signed boundary tests. -/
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

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩


include cover
omit [T2Space X] [T2Space T] [CompactSpace T] in
lemma face_of_exterior (hz : x ∉ (𝓡∂ 3).interior X) : x ∈ Set.range Y.map := by
  rw [cover]
  exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_left hz

include H L hm h hu

theorem conditions (e : AsymptoticEnd X) : Conditions R := by
  refine ⟨H,hu,?_,?_⟩
  · intro y hy
    obtain ⟨p,rfl⟩ := face_of_exterior cover hy
    exact boundary_norm L p
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  intro z
  by_cases hz : z ∈ (𝓡∂ 3).interior X
  · have ho : IsOpen ((𝓡∂ 3).interior X) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
    obtain ⟨K,hk,hs,hc⟩ := local_compact_nhds (ho.mem_nhds hz)
    exact ⟨K,hk,H.interior_integral e hu hc hs⟩
  obtain ⟨p,rfl⟩ := face_of_exterior cover hz
  obtain ⟨C,_,hb⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (Y.map p), defect R x ≤ C := by
    rcases h.dichotomy p with hp|hp
    · exact positive_bound H L cover hm hp
    exact zero_bound H L cover hm hp
  obtain ⟨K,hk,hs,hc⟩ := local_compact_nhds hb
  refine ⟨K,hk,?_⟩
  have hi := (continuousOn_const (c := C)).integrableOn_compact (μ := d.volume) hc
  apply hi.mono' (measurable_defect R).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (defect_nonneg R y)]
  exact hs hy

variable [ConnectedSpace X]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include A

theorem intrinsic_vanish (hn : 0 < R.N x) : Vanishes R x :=
  H.of_numerator hn (A.zero (conditions H L cover hm hu h e) hn)

theorem intrinsic_closed (hn : 0 < R.N x) (r s : SpatialTangent x) :
    R.N x * (d.metric.inner x (d.connection R.Y x r) s -
      d.metric.inner x (d.connection R.Y x s) r) =
      δ R.N x r * d.metric.inner x (R.Y x) s -
      δ R.N x s * d.metric.inner x (R.Y x) r := by
  have hx : x ∈ (𝓡∂ 3).interior X := by
    by_contra hx
    exact hn.ne' ((conditions H L cover hm hu h e).boundary x hx)
  exact H.closed (hu x hx) (intrinsic_vanish H L cover hm hu h A hn) r s

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
