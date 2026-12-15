import JSPPenrose.TaperedTerminalGerm
import JSPPenrose.UniformDepthClock

/-! Normalize the collar so the attached part occupies a single interval from minus one to zero over every component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open EmbeddedSurface

variable {X : Y.UnitNormalField data} {D η : ℝ}

variable [CompactSpace S]

open NormalCollarData

variable {a b : ℝ} [Fact (a < b)]

attribute [local instance] faceStripAtlas faceStripSmooth


open RestCorrection

variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable {R : ℝ} (T : FaceTube X) (P : FaceProfile X σ D η) (A : DepthClock P.depth)

theorem FaceProfile.uniform_depth (hD : D ≤ 1) : Nonempty (DepthClock P.depth) :=
  DepthClock.exists_of_compact P.depth_smooth P.depth_pos (fun z => (P.fits z).trans_le hD)

namespace FaceTube
omit [CompactSpace S]

def normalized : OpenPartialHomeomorph M (ℝ × S) :=
  T.chart.symm.trans A.chart.toHomeomorph.toOpenPartialHomeomorph

theorem normalized_source : (T.normalized P A).source = T.chart.target := by
  ext p
  exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem normalized_smooth :
    ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ (T.normalized P A) (T.normalized P A).source := by
  rw [T.normalized_source P A]
  exact A.chart.contMDiff.comp_contMDiffOn T.backward

theorem normalized_back :
    ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ (T.normalized P A).symm (T.normalized P A).target :=
  T.forward.comp A.chart.symm.contMDiff.contMDiffOn (fun _ h => h.2)

theorem normalized_depth (p : M) :
    (-1 ≤ (T.normalized P A p).1 ↔ -P.depth (T.chart.symm p).2 ≤ (T.chart.symm p).1) ∧
    (-1 < (T.normalized P A p).1 ↔ -P.depth (T.chart.symm p).2 < (T.chart.symm p).1) ∧
    ((T.normalized P A p).1 = -1 ↔ (T.chart.symm p).1 = -P.depth (T.chart.symm p).2) := by
  let z := (T.chart.symm p).2
  let t := (T.chart.symm p).1
  have hl := (A.monotone z).le_iff_le (a:= -P.depth z) (b:=t)
  have hh := (A.monotone z).lt_iff_lt (a:= -P.depth z) (b:=t)
  have he : (A.chart (t,z)).1 = (A.chart (-P.depth z,z)).1 ↔ t = -P.depth z :=
    (A.monotone z).injective.eq_iff
  rw [A.terminal] at hl hh he
  exact ⟨hl,hh,he⟩

theorem normalized_upper {t : ℝ} (p : M) (ht : 0 ≤ t) :
    (T.normalized P A p).1 ≤ t ↔ (T.chart.symm p).1 ≤ t := by
  have hh := (A.monotone (T.chart.symm p).2).le_iff_le
    (a:=(T.chart.symm p).1) (b:=t)
  rw [A.outer _ ht] at hh
  exact hh

theorem normalized_target {x : ℝ × S} (hD : 2*D < R)
    (hr : R < T.width) (hx : x.1 ∈ Icc (-1-D) R) :
    x ∈ (T.normalized P A).target := by
  have hd := P.scale_pos.trans P.scale_lt
  have hr₀ : 0 ≤ R := by linarith
  let s := (A.chart.symm x).1
  have hix : (A.chart (s,x.2)).1 = x.1 := congrArg Prod.fst (A.chart.apply_symm_apply x)
  have hs : s ≤ R := by
    apply (A.monotone x.2).le_iff_le.mp
    rw [hix,A.outer _ hr₀]
    exact hx.2
  have h₁ : -D-P.depth x.2 ≤ s := by
    apply (A.monotone x.2).le_iff_le.mp
    rw [A.inner (show -D-P.depth x.2 ≤ -P.depth x.2 by linarith),hix]
    simp only
    linarith only [hx.1]
  refine ⟨mem_univ _,?_⟩
  change A.chart.symm x ∈ T.chart.source
  rw [T.source]
  have h₂ : P.depth x.2 < D := P.fits _
  exact ⟨⟨show -T.width < s by linarith,hs.trans_lt hr⟩,mem_univ _⟩

theorem normalized_inverse {z : S} {t : ℝ} (ht : t ≤ -1) :
    (T.normalized P A).symm (t,z) = T.chart (t+1-P.depth z,z) :=
  congrArg T.chart (A.inv_inner z ht)

theorem normalized_outer {z : S} {t : ℝ} (ht : 0 ≤ t) :
    (T.normalized P A).symm (t,z) = T.chart (t,z) :=
  congrArg T.chart (A.inv_outer z ht)

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
