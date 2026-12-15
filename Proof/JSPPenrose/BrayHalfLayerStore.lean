import JSPPenrose.BrayHalfSelectedCost

/-! The Euclidean store used in shell selection is controlled by the original and bent tests. -/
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

local instance BrayHalfLayerStoreMeas : MeasurableSpace M := borel M
local instance BrayHalfLayerStoreBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}
variable [T2Space M] {B Z δ : ℝ} {w v φ : M → ℝ}


theorem far_nonnegative (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (R : ℝ) (f g : M → ℝ) : 0 ≤ farCost D c R f g :=
  add_nonneg (add_nonneg (kinetic_nn _ _ _) (mul_nonneg (by norm_num) (kinetic_nn _ _ _)))
    (mul_nonneg (by positivity) (squareMass_nn _ _ _))

theorem pair_compare (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (hr : a < r)
    (hb : ∀ x ∈ band r R, ComparableAt D c x) :
    pairEnergy (band r R) F G ≤ 4 * pairKinetic D (annulus c r R) f g := by
  unfold pairEnergy pairKinetic
  rw [mul_add]
  exact add_le_add (hf.kinetic_compare hi he hr hb).1 (hg.kinetic_compare hi he hr hb).1

theorem low_compare (hg : OnTail c a g G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (hr : a < R)
    (hb : ∀ x : SpatialPoint, R < ‖x‖ → ComparableAt D c x) :
    low R G 0 ≤ 2000 * (1/(1000*R^2) * squareMass D (annulus c (4*R) (5*R)) g) := by
  have hR := he.positive.trans hr
  have h₁ := hg.osc_compare hi he (by linarith : a < R*4) (R:=R*(9/2))
    (fun x hx => hb x ((by linarith : R < R*4).trans hx.1))
  have h₂ := squareMass_mono (annulus_mono (by linarith : 4*R ≤ R*4) (by linarith : R*(9/2) ≤ 5*R))
    (integrable_annulus (f:=fun x => g x ^2) D (he.mono (by linarith : a ≤ 4*R)) (5*R)
      (hg.smooth.continuous.pow 2))
  unfold low Shell.side
  refine (div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (sq_nonneg _)).trans_eq ?_
  ring

theorem far_compare (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (hr : a < R)
    (hb : ∀ x : SpatialPoint, R < ‖x‖ → ComparableAt D c x) :
    pairEnergy (band R (R*5)) F G + low R G 0 ≤ 2040 * farCost D c R f g := by
  rw [mul_comm R 5]
  have h₁ := pair_compare hf hg hi he hr (R:=5*R) (fun x hx => hb x hx.1)
  have h₂ := low_compare hg hi he hr hb
  unfold pairKinetic at h₁
  unfold farCost
  linarith only [h₁,h₂,low_nn R G 0,kinetic_nn D (annulus c R (5*R)) f,
    kinetic_nn D (annulus c R (5*R)) g]

theorem core_compare (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (hr : a < r) (hu : r ≤ R)
    (hp : ∀ p, 0 < D.scalarCurvature p) (ht : SmallTail D c a ε) :
    pairEnergy (band r R) F G ≤ 4 * sumCore D U c R f g := by
  have h₁ := pair_compare hf hg hi he hr (R:=R) (fun x hx => ht.base (hr.trans hx.1))
  have h₂ := sumCore_growth hp he hr.le hu hf.smooth hg.smooth
  linarith only [h₁,h₂,sumCore_nonneg hp U c r f g]

theorem store_control (hf : OnTail c a f F) (hg : OnTail c a g G)
    (hw : OnTail c a w F) (hv : OnTail c a v G)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (he : Tail U c a) (hr : a < r) (hu : r ≤ R/2)
    (hp : ∀ p, 0 < D.scalarCurvature p) (ht : SmallTail D c a ε)
    (hb : ∀ x : SpatialPoint, R/2 < ‖x‖ → ComparableAt data c x) :
    Shell.store r R F G ≤ 4 * sumCore D U c (R/2) w v +
      4 * pairKinetic data (annulus c (R/2) R) f g + 2040 * farCost data c R f g := by
  have hR : 0 < R := by linarith only [he.positive,hr,hu]
  have ha := hr.trans_le hu
  have hs := core_compare hw hv hi he hr hu hp ht
  have hj := pair_compare hf hg hi he ha (R:=R) (fun x hx => hb x hx.1)
  have hk := far_compare hf hg hi he (by linarith : a < R)
    (fun x hx => hb x ((by linarith : R/2 < R).trans hx))
  unfold Shell.store
  rw [pairEnergy_split hf.euclidean hg.euclidean (by linarith : r ≤ R) (by linarith),
    pairEnergy_split hf.euclidean hg.euclidean hu (by linarith : R/2 ≤ R)]
  linarith only [hs,hj,hk]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
