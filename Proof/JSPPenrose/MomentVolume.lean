import JSPPenrose.MomentLapseLaw

/-! The chart volume factor is smooth and strictly positive even at a physical boundary point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


def gram (P : Window o) (d : SmoothInitialData X) (x : X) : Matrix J J ℝ :=
  fun i j => pair d (P.field i) (P.field j) x

def volumeFactor (P : Window o) (d : SmoothInitialData X) (x : X) :=
  Real.sqrt (P.gram d x).det

lemma gram_reg (d : SmoothInitialData X) : C∞ (fun x => (P.gram d x).det) := by
  have h (i j : J) : C∞ (fun x => P.gram d x i j) := pair_reg d (P.field_reg i) (P.field_reg j)
  simp only [Matrix.det_fin_three]
  exact (((((((h _ _).mul (h _ _)).mul (h _ _)).sub
    (((h _ _).mul (h _ _)).mul (h _ _))).sub
    (((h _ _).mul (h _ _)).mul (h _ _))).add
    (((h _ _).mul (h _ _)).mul (h _ _))).add
    (((h _ _).mul (h _ _)).mul (h _ _))).sub
    (((h _ _).mul (h _ _)).mul (h _ _))

variable {P}

lemma Flat.gram_pos (h : P.Flat x) (d : SmoothInitialData X) : (P.gram d x).PosDef := by
  let A := (Patch.diff C x).inverse
  let form := (d.metric.inner x).toBilinForm.comp A.toLinearMap A.toLinearMap
  let b := (EuclideanSpace.basisFun J ℝ).toBasis
  have hs : form.IsSymm := ⟨fun v w => d.metric.symm _ _ _⟩
  have hp : form.toQuadraticMap.PosDef := by
    intro v hv
    change 0 < d.metric.inner x (A v) (A v)
    apply d.metric.pos
    intro he
    have eq : Patch.diff C x (A v) = v := (Chart.coord h.1).axes_right v
    exact hv (by rw [← eq,he,map_zero])
  have hm := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b form hs).mp hp
  have he : form.toMatrix b = P.gram d x := by
    ext i j
    change form.toMatrix b i j = d.metric.inner x
      (P.χ x • axes C (basis i) x) (P.χ x • axes C (basis j) x)
    rw [h.2.self_of_nhds,one_smul,one_smul,LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [he] at hm

lemma Flat.volume_pos (h : P.Flat x) (d : SmoothInitialData X) :
    0 < P.volumeFactor d x := Real.sqrt_pos.mpr (h.gram_pos d).det_pos

lemma Flat.volume_reg (h : P.Flat x) (d : SmoothInitialData X) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (P.volumeFactor d) x :=
  (Real.contDiffAt_sqrt (h.gram_pos d).det_pos.ne').contMDiffAt.comp x (P.gram_reg d x)

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
