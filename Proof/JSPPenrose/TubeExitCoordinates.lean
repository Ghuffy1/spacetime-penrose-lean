import JSPPenrose.ProfileExitProduct

/-! Coordinates of increasing auxiliary time on the entire normal tube, with the same variable depth as the inserted profile. -/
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

def FaceProfile.orient (P : FaceProfile X σ D η) : (ℝ × S) ≃ₜ (S × ℝ) :=
  (Homeomorph.prodComm ℝ S).trans (timeScaling P.weight P.weight_smooth P.weight_ne).toHomeomorph

theorem FaceProfile.orient_smooth (P : FaceProfile X σ D η) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) model ∞ P.orient :=
  contMDiff_snd.prodMk (contMDiff_fst.mul (P.weight_smooth.comp contMDiff_snd))

theorem FaceProfile.orient_back (P : FaceProfile X σ D η) :
    ContMDiff model (𝓘(ℝ,ℝ).prod (𝓡 2)) ∞ P.orient.symm :=
  (contMDiff_snd.mul ((P.weight_smooth.inv₀ P.weight_ne).comp contMDiff_fst)).prodMk contMDiff_fst

namespace FaceTube
variable (T : FaceTube X) (P : FaceProfile X σ D η)

def exit (T : FaceTube X) (P : FaceProfile X σ D η) :
    OpenPartialHomeomorph M (S × ℝ) :=
  T.chart.symm.trans P.orient.toOpenPartialHomeomorph

theorem exit_value (p : M) : T.exit P p =
    ((T.chart.symm p).2,(T.chart.symm p).1 * -(P.depth (T.chart.symm p).2)⁻¹) := rfl

theorem exit_time (p : M) :
    (T.exit P p).2 = -(T.chart.symm p).1 / P.depth (T.chart.symm p).2 := by
  rw [T.exit_value]
  simp only [mul_neg,div_eq_mul_inv,neg_mul]

theorem exit_location (p : M) :
    (T.chart.symm p).1 = -(T.exit P p).2 * P.depth (T.chart.symm p).2 := by
  rw [T.exit_time,neg_div,neg_neg,div_mul_cancel₀ _ (P.depth_pos _).ne']

theorem exit_source : (T.exit P).source = T.chart.target := by
  ext p
  exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem exit_smooth : ContMDiffOn (𝓡∂ 3) model ∞ (T.exit P) (T.exit P).source := by
  rw [T.exit_source]
  exact P.orient_smooth.comp_contMDiffOn T.backward

theorem exit_back : ContMDiffOn model (𝓡∂ 3) ∞ (T.exit P).symm (T.exit P).target :=
  T.forward.comp P.orient_back.contMDiffOn (fun _ h => h.2)

theorem exit_inverse (z : S × ℝ) :
    (T.exit P).symm z = T.chart (-z.2 * P.depth z.1,z.1) := by
  change T.chart (z.2 * (-(P.depth z.1)⁻¹)⁻¹,z.1) = _
  rw [inv_neg,inv_inv,mul_neg,neg_mul]

theorem exit_target (z : S × ℝ) :
    z ∈ (T.exit P).target ↔ -z.2 * P.depth z.1 ∈ Ioo (-T.width) T.width := by
  change (z ∈ (univ : Set (S × ℝ)) ∧
    (z.2 * (-(P.depth z.1)⁻¹)⁻¹,z.1) ∈ T.chart.source) ↔ _
  rw [T.source,inv_neg,inv_inv,mul_neg,neg_mul]
  simp

end FaceTube

end JSPPenrose.FixedProfileJet.ExhaustionData
