import JSPPenrose.BrayHalfCylinderShell
import JSPPenrose.BrayHalfRayLive

/-! Reduction to a bounded annulus. The second test pays a definite
zeroth-order cost there, forcing the desired zero value at infinity. -/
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

local instance BrayHalfShellPairMeas : MeasurableSpace M := borel M
local instance BrayHalfShellPairBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfShellPairDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfShellPairDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

variable {A} [T2Space M]


def farCost (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (r : ℝ) (f g : M → ℝ) :=
  kinetic data (annulus c r (5*r)) f + 1/10 * kinetic data (annulus c r (5*r)) g +
    1/(1000*r^2) * squareMass data (annulus c (4*r) (5*r)) g

structure ShellPair (data : SmoothInitialData M) (U : Set M) (c : SmoothCoordinateChart M)
    (r : ℝ) (f g : M → ℝ) : Prop where
  first : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f
  second : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g
  seam : ∀ p ∈ frontier U, f p = g p
  live : ∃ p ∈ U \ chartOuterTail c r, f p ≠ 0 ∨ g p ≠ 0
  bound : setEnergy data (U \ chartOuterTail c r) f +
    setEnergy data (U \ chartOuterTail c r) g + farCost data c r f g ≤ 0

namespace Cylindrical

theorem zero_bound (data : SmoothInitialData M) (ho : MeasurableSet W)
    (hh : ∀ p ∈ W, f p = 0) : 0 ≤ setEnergy data W f := by
  apply setIntegral_nonneg ho
  intro x hx
  rw [Capacity.density,hh x hx]
  simpa using sq_nonneg (speed data f x)

theorem kinetic_part (he : Tail U c r) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (s : Bool) :
    kinetic data (annulus c r (5*r)) f ≤
      kinetic data (chartOuterTail c r ∩ sideRegion c (25*r) (25*r) s) f := by
  have ht : 5*r < 25*r := by linarith only [he.positive]
  have hh : IntegrableOn (fun x => speed data f x ^ 2)
      (U ∩ sideRegion c (25*r) (25*r) s) data.volume := by
    cases s
    · exact integrable_cube data he (speed_sq_continuous data hf)
        (by linarith only [he.positive])
    exact integrable_ball data he (speed_sq_continuous data hf) _
  refine kinetic_mono ?_ (hh.mono_set (fun _ (hx : _ ∈ chartOuterTail c r ∩ sideRegion c (25*r) (25*r) s) =>
    ⟨he.inside hx.1,hx.2⟩))
  intro p hp
  refine ⟨hp.1,?_⟩
  cases s
  · intro _ i
    have hl : |c.chart p i| ≤ ‖c.chart p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c.chart p) i
    exact hl.trans_lt ((annulus_norm hp).2.trans_lt ht)
  exact annulus_ball ht hp

variable [SigmaCompactSpace M]

theorem shell_pair (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hn : data.volume (frontier U) = 0)
    (he : Tail U c R) (hr : R < r)
    (ha : Disjoint A.O (chartOuterTail c r)) (hg : Axis.Flat data c r) :
    ∃ f g, ShellPair data U c r f g := by
  have hv := he.mono hr.le
  have ht : r < 25*r := by linarith only [hv.positive]
  obtain ⟨f,g,h⟩ := pair hi hn hv ha hg
  have hp := h.bound
  rw [front hv hg h.first] at hp
  have hm := back hv hi A.open_side hg h.second
  refine ⟨f,g,h.first,h.second,h.seam,?_,?_⟩
  · by_contra! hzero
    have ho := A.open_side.measurableSet.diff (tail_open c r).measurableSet
    have h₁ := zero_bound data (f:=f) ho (fun p hq => (hzero p hq).1)
    have h₂ := zero_bound data (f:=g) ho (fun p hq => (hzero p hq).2)
    have h₃ : 0 ≤ 1/(1000*r^2) * squareMass data (annulus c (4*r) (5*r)) g :=
      mul_nonneg (by positivity) (squareMass_nn _ _ _)
    have h₄ := kinetic_nn data (chartOuterTail c r ∩ cube c (25*r)) f
    have h₅ := kinetic_nn data (chartOuterTail c r ∩ ballSide c (25*r)) g
    rcases h.live with ⟨p,hp',hf⟩|⟨p,hp',hg'⟩
    · have hl : 0 < kinetic data (chartOuterTail c r ∩ cube c (25*r)) f :=
        kinetic_live (s:=false) he hr ht h.first hp' hf (fun p hq => (hzero p hq).1)
      linarith only [hp,hm,h₁,h₂,h₃,hl,h₅]
    have hl : 0 < kinetic data (chartOuterTail c r ∩ ballSide c (25*r)) g :=
      kinetic_live (s:=true) he hr ht h.second hp' hg' (fun p hq => (hzero p hq).2)
    linarith only [hp,hm,h₁,h₂,h₃,hl,h₄]
  have hf := kinetic_part (data:=data) hv h.first false
  have hg' := kinetic_part (data:=data) hv h.second true
  simp only [sideRegion,Bool.false_eq_true,ite_false,ite_true] at hf hg'
  unfold farCost
  linarith only [hp,hm,hf,hg']

end Cylindrical

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
