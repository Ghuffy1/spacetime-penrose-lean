import JSPPenrose.BrayHalfOuterLimit
import JSPPenrose.BrayHalfOuterCompetitor

/-! Sharp exterior flux control without a uniform bound on the geometry
of collars of the moving hypersurfaces. -/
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

local instance BrayHalfOuterFluxMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterFluxBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}


def normalDivergence (D : SmoothInitialData M) (g w : M → ℝ) :=
  D.scalarGreenIntegrand g (normalWeight D g w)

theorem normalDivergence_compact (D : SmoothInitialData M) (g : M → ℝ)
    (hk : HasCompactSupport w) : HasCompactSupport (normalDivergence D g w) := by
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport _ _
    (fun h => hn (weight_support D g w h)))

theorem normalDivergence_cont (D : SmoothInitialData M)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hr : regularOn g w) : Continuous (normalDivergence D g w) :=
  D.scalarGreenIntegrand_continuous hg (weight_smooth D hg hw hr)

theorem normal_flux [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w)
    (hk : HasCompactSupport w) (hr : regularOn g w)
    (hn : ∀ x, 0 ≤ w x) (hθ : Continuous θ) (hle : ∀ x, w x ≤ θ x)
    (hf : Transition W f) :
    -(∫ x, f x * normalDivergence D g w x ∂D.volume) ≤
      ∫ x, θ x * speed D f x ∂D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hh := weight_smooth D hg hw hr
  have hh' : HasCompactSupport (normalWeight D g w) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (weight_support _ _ _)
  let F := fun x => (1 - f x) * normalWeight D g w x
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F := (contMDiff_const.sub hf.smooth).mul hh
  have hF' : HasCompactSupport F := hh'.mul_left
  have hv := green_integrable D hg hh hh'
  have hu : Integrable (fun x => f x * normalDivergence D g w x) D.volume :=
    (hf.smooth.continuous.mul (normalDivergence_cont D hg hw hr)).integrable_of_hasCompactSupport
      (normalDivergence_compact D g hk).mul_left
  have he : (∫ x, normalDivergence D g w x ∂D.volume) -
      (∫ x, f x * normalDivergence D g w x ∂D.volume) ≤
      (∫ x, D.scalarGreenIntegrand g F x ∂D.volume) + ∫ x, θ x * speed D f x ∂D.volume := by
    have hi₁ : Integrable (normalDivergence D g w) D.volume := hv
    have hi₂ := green_integrable D hg hF hF'
    have hi₃ := integrable_speed D hf hθ
    rw [← integral_sub hi₁ hu,← integral_add hi₂ hi₃]
    apply integral_mono (hi₁.sub hu) (hi₂.add hi₃)
    intro x
    simp only [Pi.sub_apply,Pi.add_apply,normalDivergence,F,green_product D hg hw hr hf.smooth]
    linarith only [mul_le_mul_of_nonneg_left (d_normal_le D f g x) (hn x),
      mul_le_mul_of_nonneg_right (hle x) (speed_nonneg D f x)]
  simpa only [normalDivergence,green D hi hg hh hh',green D hi hg hF hF',zero_sub,zero_add] using he

theorem OuterCut.flux [SigmaCompactSpace M] (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hk : HasCompactSupport w) (hr : regularOn g w)
    (hn : ∀ x, 0 ≤ w x) (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ)
    (hc : HasCompactSupport θ) (hle : ∀ x, w x ≤ θ x) :
    -(∫ x in outside g, normalDivergence D g w x ∂D.volume) ≤
       ∫ x in outside g, speed D θ x ∂D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let z := fun x => -normalDivergence D g w x - speed D θ x
  have hv := normalDivergence_cont D h.smooth hw hr
  have hv' := normalDivergence_compact D g hk
  have hu : Continuous (speed D θ) := D.defining_gradient_norm_continuous _ hθ
  have hu' : HasCompactSupport (speed D θ) := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_speed D _)
  have hz : Continuous z := hv.neg.sub hu
  have hz' : HasCompactSupport z := hv'.neg.sub hu'
  have hfr : IsCompact (frontier (outside g)) := by
    refine hH.of_isClosed_subset isClosed_frontier (Subset.trans ?_ h.wall)
    intro x hx
    have hm := closure_minimal (show outside g ⊆ {x | 0 ≤ g x} from fun y hy => (show 0 < g y from hy).le)
      (isClosed_le continuous_const h.smooth.continuous) hx.1
    have ho : IsOpen (outside g) := isOpen_lt continuous_const h.smooth.continuous
    exact le_antisymm (le_of_not_gt (fun ht => hx.2 (ho.interior_eq.ge ht))) hm
  obtain ⟨C,hb⟩ := weighted_cost (W:=outside g) D hθ hc (fun x => (hn x).trans (hle x))
  have hb' (f) (hf : Transition (outside g) f) :
      (∫ x, f x * z x ∂D.volume) ≤
        C * (cost D (fun _ => 1) f - area D (outside g) (fun _ => 1)) := by
    have ha : Integrable (fun x => f x * normalDivergence D g w x) D.volume :=
      (hf.smooth.continuous.mul hv).integrable_of_hasCompactSupport hv'.mul_left
    have hd : Integrable (fun x => f x * speed D θ x) D.volume :=
      (hf.smooth.continuous.mul hu).integrable_of_hasCompactSupport hu'.mul_left
    have ha' : Integrable (fun x => -(f x * normalDivergence D g w x)) D.volume := ha.neg
    simp only [z,mul_sub,mul_neg]
    rw [integral_sub ha' hd,integral_neg]
    linarith only [normal_flux D hi h.smooth hw hk hr hn hθ.continuous hle hf,hb f hf]
  have he := interior_min_limit D h.smooth.continuous hz hz'
    (fun _ h₁ h₂ h₃ => min_bound (transition_exists hfr) hz hz' (h.control _ h₁ h₂ h₃) h₃ hb')
  have ha : IntegrableOn (fun x => -normalDivergence D g w x) (outside g) D.volume :=
    (hv.integrable_of_hasCompactSupport hv').neg.integrableOn
  have hd : IntegrableOn (speed D θ) (outside g) D.volume :=
    (hu.integrable_of_hasCompactSupport hu').integrableOn
  unfold z at he
  rw [integral_sub ha hd,integral_neg] at he
  exact sub_nonpos.mp he

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

