import JSPPenrose.BrayHalfLayerLive
import JSPPenrose.BrayHalfLayerChange
import JSPPenrose.BrayHalfLayerBalance

/-! Exclusion of the compactified test when the exterior spectral bound has a strict gap. -/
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

local instance BrayHalfLayerExclusionMeas : MeasurableSpace M := borel M
local instance BrayHalfLayerExclusionBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


theorem LayerChange.mono (h : LayerChange D data U c a R ε φ) (hab : a ≤ b) :
    LayerChange D data U c b R ε φ :=
  ⟨h.smooth,h.positive,fun p hp => h.one _ (tail_mono c hab hp),
    fun _ hx => h.metric _ (hab.trans_lt hx),h.core⟩

theorem LayerChange.excludes (h : LayerChange D data U c a R ε φ)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (ho : IsOpen U)
    (hp : ∀ p, 0 < D.scalarCurvature p) (hint : Integrable D.scalarCurvature D.volume)
    (ht : SmallTail D c a ε) (hb : LowerCost D U B) (hg : Gap B E ε)
    (hz : ChopConstant Z) (hZ : 0 < Z) (ht' : (3*Z+1)*t ≤ ε)
    (hs : ShellPair data U c R f g) (hF : OnTail c a f F) (hG : OnTail c a g G)
    (hsel : Selection ρ t C R r F G m) (ha : a < R*ρ)
    (hl : -(16*Real.pi*E+ε)*m^2 - ε*Shell.store (R*ρ) R F G ≤
        potential (Shell.transition R) (curvature (bend (c.metricInCoordinates D) R)) F +
          potential (Shell.transition R) (curvature (bend (c.metricInCoordinates D) R)) G) :
    False := by
  have h₁ := hsel.lower
  have h₂ := hsel.upper
  have h₃ := he.positive
  have hr : a < r*4 := by linarith
  have hr' : r*4 ≤ R/2 := by linarith
  have hR : a < R/2 := hr.trans_le hr'
  have hu : R*ρ < R/2 := by linarith
  have hw := h.values he hF
  have hv := h.values he hG
  have hs' : ∀ p ∈ frontier U, (φ*f) p = (φ*g) p :=
    fun p hx => by simp only [Pi.mul_apply,hs.seam p hx]
  have hh := hb.selected hi he ho hr hp hint ht hz hZ hg.pos hw hv hs' hsel
  have hh' := sumCore_growth hp he hr.le hr' hw.smooth hv.smooth
  have hh'' := pairKinetic_nonneg D (annulus c (r*4) (R/2)) (φ*f) (φ*g)
  have hcost : m^2*B ≤ 2*(sumCore D U c (R/2) (φ*f) (φ*g) +
      (3*Z+1)*t*Shell.store (R*ρ) R F G + ε*m^2) := by linarith only [hh,hh',hh'']
  have hstore := store_control hF hG hw hv hi he ha hu.le hp ht
    (fun _ hx => h.compare ht (hR.trans hx))
  have hpos : ∃ p ∈ U \ chartOuterTail c R, (φ*f) p ≠ 0 ∨ (φ*g) p ≠ 0 := by
    obtain ⟨p,hp',hfg⟩ := hs.live
    exact ⟨p,hp',hfg.imp (mul_ne_zero (h.positive p).ne') (mul_ne_zero (h.positive p).ne')⟩
  have hlive := live_store hw hv hi he ho ha hu hp ht hpos
  exact hg.contra (sumCore_nonneg hp _ _ _ _ _) (pairKinetic_nonneg _ _ _ _)
    (far_nonnegative _ _ _ _ _) (store_nn _ _ _ _) (sq_nonneg m) hlive hstore ht' hcost
    (h.upper hi he hR hF hG hs hl)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
