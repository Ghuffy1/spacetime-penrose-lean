import JSPPenrose.InsertedExitProduct

/-! The product chart carried by the actual insertion, restricted to its retained interior. -/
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

open ProductCollar
variable {R β α : ℝ} {V : Set M}
set_option maxHeartbeats 540000

variable [Fact (-R < R)] {hR : R < T.width} {δ : ℝ}

variable (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result)


omit [CompactSpace S]
namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

def exitInterval : Set (S × ℝ) := univ ×ˢ Ioo (7/8 : ℝ) 1

def exitPart : OpenPartialHomeomorph M (S × ℝ) :=
  ((T.exit P).symm.restrOpen exitInterval (isOpen_univ.prod isOpen_Ioo)).symm

theorem exitPart_mem : p ∈ (T.exitPart P).source ↔
    p ∈ T.chart.target ∧ (T.exit P p).2 ∈ Ioo (7/8 : ℝ) 1 := by
  rw [← T.exit_source P]
  change (p ∈ (T.exit P).source ∧ T.exit P p ∈ exitInterval) ↔ _
  simp [exitInterval]

theorem exitPart_smooth :
    ContMDiffOn (𝓡∂ 3) model ∞ (T.exitPart P) (T.exitPart P).source :=
  (T.exit_smooth P).mono (fun _ hp => hp.1)

theorem exitPart_back :
    ContMDiffOn model (𝓡∂ 3) ∞ (T.exitPart P).symm (T.exitPart P).target :=
  (T.exit_back P).mono (fun _ hp => hp.1)

end FaceTube

def SignedInsertion.terminalChart
    (I : SignedInsertion T P hR k W Δ δ m C ε r d l u scale result) :
    TerminalChart result S where
  chart := T.exitPart P
  forward := T.exitPart_smooth P
  inverse := T.exitPart_back P
  lapse := P.exitLapse
  horizontal := P.exitMetric
  field p hp := by
    obtain ⟨hu,ht⟩ := (T.exitPart_mem P).mp hp
    exact (I.exit_fields hu (Ioo_subset_Ioc_self ht)).1
  form p hp := by
    obtain ⟨hu,ht⟩ := (T.exitPart_mem P).mp hp
    exact (I.exit_fields hu (Ioo_subset_Ioc_self ht)).2

end JSPPenrose.FixedProfileJet.ExhaustionData
