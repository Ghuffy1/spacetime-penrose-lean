import JSPPenrose.BrayHalfFoldPeriod
import JSPPenrose.BrayHalfFoldTile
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

local instance BrayHalfFoldBandMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldBandBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldBandDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldBandDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open JSPPenrose.BrayHalf.Rectangle
variable {F : Potential M} {δ γ : Plane → M} {x y : Plane} {n m : ℤ}


structure Band (δ : Plane → M) : Prop where
  continuous : ∀ x, |x.1| < 3/2 → ContinuousAt δ x
  side : ∀ x, |x.1| < 3/2 → δ x ∈ A.collar
  reflect : ∀ x y, |x.1| < 3/2 → |y.1| < 3/2 → x.2 = y.2 →
    (x.1 + y.1 = 2 ∨ x.1 + y.1 = -2) → δ x ∈ A.O ∧ δ y = A.R (δ x)

def Stream (F : Potential M) (δ : Plane → M) : Prop :=
  ∀ x, |x.1| < 3/2 → ∃ a, ∀ᶠ y in 𝓝 x, F.v (δ x) (δ y) = a + y.1

def run (δ : Plane → M) (p : Plane) : A.Double :=
  let j := Tile.choose p
  (A.port j.sheet).symm (δ (Tile.span j.sheet j.index p))

variable {A}

theorem Band.run_eq (h : A.Band δ) (hx : x ∈ Tile.band s n) :
    A.run δ x = (A.port s).symm (δ (Tile.span s n x)) := by
  let j := Tile.choose x
  change (A.port j.sheet).symm (δ (Tile.span j.sheet j.index x)) = _
  have hj := j.valid
  by_cases ht : j.sheet = s
  · rw [ht] at hj ⊢
    rw [Tile.unique hj hx]
  have ht' : j.sheet = !s := by cases s <;> cases he : j.sheet <;> simp_all
  rw [ht'] at hj ⊢
  obtain ⟨ho,he⟩ := h.reflect _ _ hx hj rfl (Tile.adjacent hx hj)
  have htarg : δ (Tile.span s n x) ∈ (A.port s).target := h.side _ hx
  let z := (A.port s).symm (δ (Tile.span s n x))
  have hz : z ∈ (A.port s).source := (A.port s).map_target htarg
  have hz' : A.port s z = δ (Tile.span s n x) := (A.port s).right_inv htarg
  have hh := A.other_source hz (by rw [hz']; exact ho)
  have hq : A.port (!s) z = δ (Tile.span (!s) j.index x) := by
    rw [(A.port_overlap hz hh).2.self_of_nhds,comp_apply,hz',he]
  rw [← hq]
  exact (A.port (!s)).left_inv hh

theorem Band.run_source (h : A.Band δ) (hx : x ∈ Tile.band s n) :
    A.run δ x ∈ (A.port s).source := by
  rw [h.run_eq hx]
  exact (A.port s).map_target (h.side _ hx)

theorem Band.run_port (h : A.Band δ) (hx : x ∈ Tile.band s n) :
    A.port s (A.run δ x) = δ (Tile.span s n x) := by
  rw [h.run_eq hx]
  exact (A.port s).right_inv (h.side _ hx)

theorem Band.run_continuous (h : A.Band δ) : Continuous (A.run δ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨s,n,hx⟩ := Tile.cover x
  have hc : ContinuousAt ((A.port s).symm ∘ δ ∘ Tile.span s n) x :=
    (((A.port s).continuousAt_symm (h.side _ hx)).comp (h.continuous _ hx)).comp
      (Tile.continuous s n).continuousAt
  apply hc.congr
  filter_upwards [(Tile.open_band s n).eventually_mem hx] with y hy
  exact (h.run_eq hy).symm

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
