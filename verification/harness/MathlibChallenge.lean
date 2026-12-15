import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A specification of the spacetime Penrose problem

This statement uses only mathlib. Its geometric inputs are a smooth metric,
a smooth symmetric tensor, a compact boundary and one exterior chart.
The local extensions used below specify the ordinary Levi-Civita contractions.
The numerical assertion needs only marginality. For rigidity we exclude
connected interior enclosures with both expansions zero. Either outermostness
condition in the question forbids these irrespective of normal orientation.
-/

noncomputable section
namespace PenroseSpec
open Bundle FiberBundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "S²" => Metric.sphere (0 : V) 1
local notation "Form" => V → Matrix (Fin 3) (Fin 3) ℝ
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "KSpace" => (ℝ × ℝ) × V
local notation "Flat" => ℝ × V

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X]

abbrev T (p : X) := TangentSpace I₃ p
abbrev Field (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  ∀ p : X, T p

structure Data (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X] where
  g : ContMDiffRiemannianMetric I₃ ∞ V (T : X → Type _)
  k : ∀ p : X, T p →L[ℝ] T p →L[ℝ] ℝ
  symm : ∀ p (v w : T p), k p v w = k p w v
  smooth : ContMDiff I₃ ((I₃).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) p (k p))
  compact : IsCompact ((I₃).boundary X)

variable (d : Data X)

def connection : CovariantDerivative I₃ V (T : X → Type _) :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I₃ ∞ V (T : X → Type _) :=
    ⟨d.g.inner, d.g.contMDiff, fun _ _ _ => rfl⟩
  CovariantDerivative.leviCivitaConnection I₃ X

def nabla (U Y : Field X) : Field X := fun p => connection d Y p (U p)

def curvature (p : X) (a b c : T p) : T p :=
  let U : Field X := extend V a
  let Y : Field X := extend V b
  let Z : Field X := extend V c
  nabla d U (nabla d Y Z) p - nabla d Y (nabla d U Z) p -
    nabla d (VectorField.mlieBracket I₃ U Y) Z p

def dk (p : X) (u v w : T p) : ℝ :=
  let Y : Field X := extend V v
  let Z : Field X := extend V w
  δ (fun q => d.k q (Y q) (Z q)) p u -
    d.k p (connection d Y p u) (Z p) - d.k p (Y p) (connection d Z p u)

def traceK (p : X) : ℝ :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  LinearMap.trace ℝ (T p) (InnerProductSpace.continuousLinearMapOfBilin (d.k p)).toLinearMap

def scalar (p : X) : ℝ :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (T p)
  ∑ j, ∑ i, d.g.inner p (b i) (curvature d p (b i) (b j) (b j))

def normKsq (p : X) : ℝ :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (T p)
  ∑ i, ∑ j, (d.k p (b i) (b j))^2

def energyDensity (p : X) := (scalar d p + (traceK d p)^2 - normKsq d p) / 2

def current (p : X) (w : T p) : ℝ :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (T p)
  (∑ i, dk d p (b i) (b i) w) - δ (traceK d) p w

def momentumNorm (p : X) : ℝ :=
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (T p)
  Real.sqrt (∑ i, current d p (b i) ^ 2)

/-- Smooth inclusions of compact embedded two-manifolds, permitting contact. -/
def surface (S : Set X) [ChartedSpace W S] : Prop :=
  IsCompact S ∧ ContMDiff (𝓡 2) I₃ ∞ (Subtype.val : S → X) ∧
    ∀ p, Function.Injective (mfderiv (𝓡 2) I₃ (Subtype.val : S → X) p)

/-- Each normal is represented by an ambient germ at the point in question. -/
def normals (S : Set X) [ChartedSpace W S] (N : S → Field X) : Prop :=
  ∀ p : S,
    ContMDiffAt I₃ (I₃).tangent ∞ (fun q => TotalSpace.mk' V q (N p q)) p.val ∧
    (∀ᶠ q in 𝓝 p, N p q.val = N q q.val) ∧
    d.g.inner p.val (N p p.val) (N p p.val) = 1 ∧
      ∀ v, d.g.inner p.val (N p p.val) (mfderiv (𝓡 2) I₃ (Subtype.val : S → X) p v) = 0

def mean (N : Field X) (p : X) : ℝ :=
  LinearMap.trace ℝ (T p) (connection d N p).toLinearMap -
    d.g.inner p (N p) (connection d N p (N p))

def surfaceTrace (N : Field X) (p : X) : ℝ :=
  traceK d p - d.k p (N p) (N p)

/-- Switching the normal on a component merely interchanges the two zero equations. -/
def marginal : Prop :=
  let S := (I₃).boundary X
  ∀ [_a : ChartedSpace W S] [_b : IsManifold (𝓡 2) ∞ S],
    IsSmoothEmbedding (𝓡 2) I₃ ∞ (Subtype.val : S → X) →
    ∀ N : S → Field X, normals d S N → ∀ C : ConnectedComponents S,
      (∀ p : S, ConnectedComponents.mk p = C →
        mean d (N p) p.val + surfaceTrace d (N p) p.val = 0) ∨
      (∀ p : S, ConnectedComponents.mk p = C →
        mean d (N p) p.val - surfaceTrace d (N p) p.val = 0)

/-- Either reading of outermostness excludes every such double zero. -/
def noDouble : Prop :=
  ∀ (S : Set X) [_a : ChartedSpace W S] [_b : IsManifold (𝓡 2) ∞ S],
    surface S → IsConnected S → Disjoint ((I₃).boundary X) S →
    ∀ K : Set X, IsCompact K → (I₃).boundary X ⊆ K →
    closure (interior K) = K → frontier K = S → IsConnected Kᶜ →
    ∀ N : S → Field X, normals d S N →
      ¬ ∀ p : S, mean d (N p) p.val = 0 ∧ surfaceTrace d (N p) p.val = 0

structure EndChart (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X] where
  K : Set X
  compact : IsCompact K
  contains : (I₃).boundary X ⊆ K
  R : ℝ
  positive : 0 < R
  c : OpenPartialHomeomorph X V
  domain : c.source = Kᶜ
  image : c.target = {y : V | R < ‖y‖}
  smooth : ContMDiffOn I₃ 𝓘(ℝ,V) ∞ c c.source
  inverse : ContMDiffOn 𝓘(ℝ,V) I₃ ∞ c.symm c.target

variable (e : EndChart X)

def coordinates (a : ∀ p : X, T p →L[ℝ] T p →L[ℝ] ℝ) : Form :=
  fun y i j =>
    let D := mfderiv 𝓘(ℝ,V) I₃ e.c.symm y
    a (e.c.symm y) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def decay : Prop :=
  ∃ q : ℝ, 1/2 < q ∧
    (∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ i : ℕ, i ≤ 2 → ∀ x : V, R < ‖x‖ →
      ‖iteratedFDeriv ℝ i (fun y => coordinates e d.g.inner y - 1) x‖ ≤
        C * ‖x‖ ^ (-(q+(i:ℝ)))) ∧
    (∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ i : ℕ, i ≤ 1 → ∀ x : V, R < ‖x‖ →
      ‖iteratedFDeriv ℝ i (coordinates e d.k) x‖ ≤
        C * ‖x‖ ^ (-(q+1+(i:ℝ))))

def mass (E : ℝ) (P : V) := Real.sqrt (E^2 - ‖P‖^2)

def energy (g : Form) (r : ℝ) : ℝ :=
  (r^2 * ∫ w : S², let x := r • (w : V)
    ∑ i, ∑ j, (fderiv ℝ (fun y => g y i j) x (EuclideanSpace.single j 1) -
                  fderiv ℝ (fun y => g y j j) x (EuclideanSpace.single i 1)) *
                (x i / ‖x‖) ∂(volume : Measure V).toSphere) / (16 * Real.pi)

def momentum (g k : Form) (i : Fin 3) (r : ℝ) : ℝ :=
  (r^2 * ∫ w : S², let x := r • (w : V)
    ∑ j, (k x i j - (∑ a, ∑ b, (g x)⁻¹ a b * k x a b) * g x i j) *
            (x j / ‖x‖) ∂(volume : Measure V).toSphere) / (8 * Real.pi)

def fluxes (E : ℝ) (P : V) : Prop :=
  Tendsto (energy (coordinates e d.g.inner)) atTop (𝓝 E) ∧
  ∀ i, Tendsto (momentum (coordinates e d.g.inner) (coordinates e d.k) i)
    atTop (𝓝 (P i))

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

@[reducible] def distance : EMetricSpace X :=
  letI : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I₃
  letI : RiemannianBundle (T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle V (T : X → Type _) :=
    ⟨d.g.inner, d.g.contMDiff.continuous, fun _ _ _ => rfl⟩
  EMetricSpace.ofRiemannianMetric I₃ X

def complete : Prop :=
  letI : EMetricSpace X := distance d
  CompleteSpace X

def dVol : Measure X :=
  letI : EMetricSpace X := distance d
  Measure.euclideanHausdorffMeasure 3

def area (S : Set X) : ℝ :=
  letI : EMetricSpace X := distance d
  (Measure.euclideanHausdorffMeasure 2 : Measure X).real S

def enclosing (S : Set X) : Prop :=
  (∃ (_ : ChartedSpace W S) (_ : IsManifold (𝓡 2) ∞ S), surface S) ∧
    ∃ K : Set X, IsCompact K ∧ (I₃).boundary X ⊆ K ∧ S ⊆ K ∧ frontier K ⊆ S

def areaMin : ℝ := sInf (area d '' {S : Set X | enclosing S})

def η (v w : Flat) := ⟪v.2,w.2⟫ - v.1*w.1

def flatSlice : Prop :=
  ∃ A : X → Flat, IsProperMap A ∧ Topology.IsClosedEmbedding A ∧
    ContMDiff I₃ 𝓘(ℝ, Flat) ∞ A ∧ (∀ x, Function.Injective (δ A x)) ∧
    (∀ x (v w : T x), d.g.inner x v w = η (δ A x v) (δ A x w)) ∧
    ∃ n : X → Flat, ContMDiff I₃ 𝓘(ℝ, Flat) ∞ n ∧
      (∀ x, 0 < (n x).1) ∧ (∀ x, η (n x) (n x) = -1) ∧
      (∀ x (v : T x), η (n x) (δ A x v) = 0) ∧
      ∀ x (v w : T x), d.k x v w = η (δ n x v) (δ A x w)

def redshift (m : ℝ) (x : V) : ℝ := ((1 - m/(2*‖x‖))/(1 + m/(2*‖x‖)))^2

def staticMetric (m : ℝ) (x : V) (v w : V × ℝ) : ℝ :=
  (1 + m/(2*‖x‖))^4 * ⟪v.1,w.1⟫ - redshift m x * v.2 * w.2

def nullCoordinates (m : ℝ) (H : V → ℝ) (x : V) : KSpace :=
  let r := 2*m / (1 - redshift m x)
  ((-Real.exp ((r-H x)/(4*m)) * Real.sqrt (r/(2*m)-1),
    Real.exp ((r+H x)/(4*m)) * Real.sqrt (r/(2*m)-1)), ‖x‖⁻¹ • x)

def chartAtPoint (c : X → V) (p : X) : Prop :=
  ContMDiffAt I₃ 𝓘(ℝ,V) ∞ c p ∧ (mfderiv I₃ 𝓘(ℝ,V) c p).IsInvertible

/-- The Christoffel term of the isotropic metric with spatial coefficient
B and time coefficient -N, applied to constant vectors. -/
def christoffel (m : ℝ) (x : V) (v w : V × ℝ) : V × ℝ :=
  let B := fun y : V => (1 + m/(2*‖y‖))^4
  let N := redshift m
  let dB := fderiv ℝ B x
  let dN := fderiv ℝ N x
  ((2 * B x)⁻¹ • (dB v.1 • w.1 + dB w.1 • v.1 -
    ⟪v.1,w.1⟫ • gradient B x + (v.2*w.2) • gradient N x),
    (v.2*dN w.1 + w.2*dN v.1)/(2*N x))

def acceleration (m : ℝ) (H : V → ℝ) (x v w : V) : V × ℝ :=
  let Y := fun y a => (a, fderiv ℝ H y a)
  fderiv ℝ (fun y => Y y w) x v + christoffel m x (Y x v) (Y x w)

/-- The map is expressed as a time graph in exterior isotropic coordinates. -/
def exteriorAt (m : ℝ) (A : X → KSpace) (p : X) : Prop :=
  ∃ (c : X → V) (H : V → ℝ) (n : V × ℝ),
    chartAtPoint c p ∧ m/2 < ‖c p‖ ∧ ContDiffAt ℝ ∞ H (c p) ∧
    A =ᶠ[𝓝 p] nullCoordinates m H ∘ c ∧
    0 < n.2 ∧ staticMetric m (c p) n n = -1 ∧
    (∀ v : V, staticMetric m (c p) n (v, fderiv ℝ H (c p) v) = 0) ∧
    ∀ v w : T p,
      let u := mfderiv I₃ 𝓘(ℝ,V) c p v
      let t := mfderiv I₃ 𝓘(ℝ,V) c p w
      let G := fun y : V => (y,H y)
      d.g.inner p v w =
        staticMetric m (c p) (fderiv ℝ G (c p) u) (fderiv ℝ G (c p) t) ∧
      d.k p v w =
        -staticMetric m (c p) n (acceleration m H (c p) u t)

/-- Regular double-null coefficients. The radius is 2m/(1-s), where the
Kruskal coordinates satisfy -UV = s exp(1/(1-s))/(1-s). -/
def crossCoeff (m s : ℝ) :=
  -(8*m^2 / (Real.exp (1/(2*(1-s))) / Real.sqrt (1-s))^2)
def sphereCoeff (m s : ℝ) := (2*m/(1-s))^2

def pairing (b c : ℝ) (v w : KSpace) :=
  b * (v.1.1*w.1.2 + v.1.2*w.1.1) + c*⟪v.2,w.2⟫
def horizonMetric (m : ℝ) := pairing (crossCoeff m 0) (sphereCoeff m 0)
def horizonRate (m : ℝ) := pairing (deriv (crossCoeff m) 0) (deriv (sphereCoeff m) 0)

def ds (p v : KSpace) :=
  (-(v.1.1*p.1.2 + p.1.1*v.1.2)) / (Real.exp (1/(1-(0:ℝ))) / (1-0)^3)

/-- Twice the pairing of the covariant acceleration with the future normal. -/
def bend (m : ℝ) (G : V → KSpace) (x : V) (n : KSpace) (v : V) : ℝ :=
  let D := fun y => fderiv ℝ G y v
  2 * horizonMetric m (fderiv ℝ D x v) n +
    2 * ds (G x) (D x) * horizonRate m (D x) n -
    ds (G x) n * horizonRate m (D x) (D x)

def horizonAt (m : ℝ) (A : X → KSpace) (p : X) : Prop :=
  (A p).1.1 ≤ 0 ∧ 0 ≤ (A p).1.2 ∧ (A p).1.1*(A p).1.2 = 0 ∧ ‖(A p).2‖ = 1 ∧
  ∃ (c : X → V) (G : V → KSpace) (n : KSpace),
    chartAtPoint c p ∧ ContDiffAt ℝ ∞ G (c p) ∧ A =ᶠ[𝓝 p] G ∘ c ∧
    Function.Injective (fderiv ℝ G (c p)) ∧
    0 < n.1.1 ∧ 0 < n.1.2 ∧ horizonMetric m n n = -1 ∧
    ⟪(G (c p)).2,n.2⟫ = 0 ∧
    (∀ v, horizonMetric m n (fderiv ℝ G (c p) v) = 0) ∧
    (∀ v, ⟪(G (c p)).2,(fderiv ℝ G (c p) v).2⟫ = 0) ∧
    ∀ v w : T p,
      let u := mfderiv I₃ 𝓘(ℝ,V) c p v
      let t := mfderiv I₃ 𝓘(ℝ,V) c p w
      let B := bend m G (c p) n
      d.g.inner p v w =
        horizonMetric m (fderiv ℝ G (c p) u) (fderiv ℝ G (c p) t) ∧
      d.k p v w = (B u + B t - B (u+t))/4

def positiveSlice (m : ℝ) : Prop :=
  0 < m ∧ ∃ A : X → KSpace,
    IsProperMap A ∧ Topology.IsClosedEmbedding A ∧ ContMDiff I₃ 𝓘(ℝ,KSpace) ∞ A ∧
    (∀ p, Function.Injective (mfderiv I₃ 𝓘(ℝ,KSpace) A p)) ∧
    (∀ p ∈ (I₃).interior X, (A p).1.1 < 0 ∧ 0 < (A p).1.2 ∧ ‖(A p).2‖ = 1) ∧
    (∀ p ∈ (I₃).interior X, exteriorAt d m A p) ∧
    (∀ p ∈ (I₃).boundary X, horizonAt d m A p) ∧
    ∀ p ∈ (I₃).interior X, ∃ b r : ℝ, ∀ v : T p,
      let w := δ A p v
      d.g.inner p v v = -b * w.1.1 * w.1.2 + r^2 * ‖w.2‖^2

def induces (m : ℝ) : Prop := (m = 0 ∧ flatSlice d) ∨ positiveSlice d m

def Result : Prop :=
  (∃ E P, fluxes d e E P) ∧ ∀ E P, fluxes d e E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin d / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin d / (16 * Real.pi)) →
      noDouble d → induces d (mass E P))

/-- The connected, single-ended assertion with arbitrary marginal signs. -/
def Challenge : Prop :=
  ∀ (M : Type u) [_a : TopologicalSpace M] [_b : T2Space M] [_c : ConnectedSpace M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (data : Data M) (chart : EndChart M),
    chart.K.Nonempty → complete data → decay data chart →
    Integrable (energyDensity data) (dVol data) → Integrable (momentumNorm data) (dVol data) →
    (∀ p, momentumNorm data p ≤ energyDensity data p) → marginal data →
    Result data chart

/-- The normal points out of K. At a constrained maximum the outward
derivative is nonnegative. A local defining function can be extended by
zero away from its neighborhood for this test, which only differentiates at p. -/
def outward (K S : Set X) (N : S → Field X) : Prop :=
  ∀ p : S, ∀ f : X → ℝ, MDifferentiableAt I₃ 𝓘(ℝ,ℝ) f p.val →
    IsMaxOn f K p.val → 0 ≤ δ f p.val (N p p.val)

/-- For each sign some point must have positive expansion. Requiring
a single point to work for both signs also rules out componentwise trapping. -/
def outer (strong : Bool) : Prop :=
  ∀ (S : Set X) [_a : ChartedSpace W S] [_b : IsManifold (𝓡 2) ∞ S],
    IsCompact S → IsSmoothEmbedding (𝓡 2) I₃ ∞ (Subtype.val : S → X) →
    S.Nonempty → Disjoint ((I₃).boundary X) S →
    ∀ K : Set X, IsCompact K → (I₃).boundary X ⊆ K → S ⊆ K →
    closure (interior K) = K → frontier K = S →
    ∀ N : S → Field X, normals d S N → outward K S N →
      let plus := fun p : S => mean d (N p) p.val + surfaceTrace d (N p) p.val
      let minus := fun p : S => mean d (N p) p.val - surfaceTrace d (N p) p.val
      if strong then ∃ p, 0 < plus p ∧ 0 < minus p
      else (∃ p, 0 < plus p) ∧ (∃ p, 0 < minus p)

def singleEnd (M : Type*) [TopologicalSpace M] : Prop :=
  ¬ IsCompact (univ : Set M) ∧
    ∀ K : Set M, IsCompact K → ∃ L : Set M, IsCompact L ∧ K ⊆ L ∧
      ∀ x ∉ L, ∀ y ∉ L, y ∈ connectedComponentIn Kᶜ x

def assumptions : Prop :=
  singleEnd X ∧ complete d ∧ decay d e ∧
    Integrable (energyDensity d) (dVol d) ∧ Integrable (momentumNorm d) (dVol d) ∧
    (∀ p, momentumNorm d p ≤ energyDensity d p) ∧ marginal d ∧ outer d false

def conclusion : Prop :=
  (∃ E P, fluxes d e E P) ∧ ∀ E P, fluxes d e E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin d / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin d / (16 * Real.pi)) → induces d (mass E P))

/-- Original implication under the connected single-end convention. -/
def Original : Prop :=
  ∀ (M : Type u) [_a : TopologicalSpace M] [_b : T2Space M] [_c : ConnectedSpace M]
    [_f : ChartedSpace (EuclideanHalfSpace 3) M] [_g : IsManifold I₃ ∞ M]
    (data : Data M) (chart : EndChart M), assumptions data chart → conclusion data chart

def testCase : Prop :=
  assumptions d e ∧ outer d true ∧ ((I₃).boundary X).Nonempty ∧
    (∀ p, d.k p = 0) ∧ (∀ p, energyDensity d p = 0 ∧ momentumNorm d p = 0) ∧
    fluxes d e 2 0 ∧ mass 2 0 = 2 ∧ areaMin d = 64 * Real.pi ∧
    mass 2 0 = Real.sqrt (areaMin d / (16 * Real.pi))

def Sharp : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold I₃ ∞ M)
    (data : Data M) (chart : EndChart M), testCase data chart ∧ positiveSlice data 2

/-- Necessary even for an immersion anywhere in the Kruskal extension. -/
def doubleNull (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] : Prop :=
  ∃ A : M → KSpace, ∀ p ∈ (I₃).interior M,
    MDifferentiableAt I₃ 𝓘(ℝ,KSpace) A p ∧ ‖(A p).2‖ = 1 ∧
    ∃ b r : ℝ, ∀ v : T p, v ≠ 0 →
      let w := δ A p v
      0 < -b * w.1.1 * w.1.2 + r^2 * ‖w.2‖^2

def Disconnected : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold I₃ ∞ M)
    (data : Data M) (chart : EndChart M), ¬ ConnectedSpace M ∧ testCase data chart ∧
    ¬ doubleNull M ∧ ¬ induces data 2 ∧ ¬ conclusion data chart

end PenroseSpec
