import JSPPenrose.BrayHalfSmallTail

/-! The price of extending an intrinsic function to a prescribed constant at infinity. -/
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

local instance BrayHalfCutCostMeas : MeasurableSpace M := borel M
local instance BrayHalfCutCostBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

variable [T2Space M]

def ChopConstant (C : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ F : SpatialPoint → ℝ, ContDiff ℝ ∞ F →
    ∀ m, Shell.energy (side r) (chop r m F) ≤ C * (Shell.energy (side r) F + low r F m)

theorem chop_constant : ∃ C > (0:ℝ), ChopConstant C := chop_energy

theorem OnTail.cutTo_cost (h : OnTail c a f F) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (he : Tail U c a) (ho : IsOpen U) (hr : a < r*4) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hint : Integrable D.scalarCurvature D.volume) (ht : SmallTail D c a ε)
    (hc : ChopConstant C) (hε : 0 < ε) (m : ℝ) :
    setEnergy D U (cutTo c r m f) ≤ coreEnergy D U c (r*4) f +
      (3*C+1)*(Shell.energy (side r) F + low r F m) + ε*m^2 := by
  have hr' : 0 < r := by linarith only [hr,he.positive]
  have hscalar := h.chop_scalar hi he hr hp (fun _ hx => ht.cost hr hx) m
  have hch := h.chopped he hr.le m
  have hcmp (x : SpatialPoint) (hx : x ∈ side r) :=
    ht.base (hr.trans hx.1)
  have hkin := (hch.kinetic_compare hi he hr (R:=r*(9/2)) hcmp).2
  have hcost := hc r hr' F h.euclidean m
  have h₁ := ht.mass_le hp hint (show annulus c (r*4) (r*(9/2)) ⊆ chartOuterTail c a
    from fun _ hx => tail_mono c hr.le hx.1)
  have h₂ := ht.mass_le hp hint (tail_mono c (by linarith : a ≤ r*(9/2)))
  rw [he.cutTo_split ho hr.le h.smooth m hint,annulus_energy D (he.mono hr.le) _ hch.smooth]
  change kinetic D _ _ ≤ 3 * Shell.energy (side r) (chop r m F) at hkin
  linarith only [hkin,hcost,hscalar,mul_le_mul_of_nonneg_right h₁ (sq_nonneg m),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg m),low_nn r F m,energy_nn (side r) F,
    mul_nonneg hε.le (sq_nonneg m)]

omit [T2Space M] in
theorem Tail.cutTo_frontier (he : Tail U c a) (ho : IsOpen U) (hr : a ≤ r*4)
    (hz : p ∈ frontier U) (m : ℝ) (f : M → ℝ) : cutTo c r m f p = f p := by
  refine (he.cutTo_germ hr ?_ m f).eq_of_nhds
  intro h
  exact hz.2 (ho.interior_eq.ge ((he.mono hr).inside h))

def LowerCost (D : SmoothInitialData M) (U : Set M) (B : ℝ) : Prop :=
  ∀ f g : M → ℝ, ∀ m : ℝ, EndValue U f m → EndValue U g 0 →
    (∀ p ∈ frontier U, f p = g p) → m^2*B ≤ 2*(setEnergy D U f + setEnergy D U g)

def sumCore (D : SmoothInitialData M) (U : Set M) (c : SmoothCoordinateChart M)
    (r : ℝ) (f g : M → ℝ) := coreEnergy D U c r f + coreEnergy D U c r g

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
