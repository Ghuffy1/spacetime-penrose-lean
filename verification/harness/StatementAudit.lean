import Penrose
import Sharpness

/-!
Independent target checks for JSP-001037.

This module belongs to the verification harness. The proof does not import it.
The statements use the geometric primitives of the project and spell out
the cut family, density norm, fluxes, horizon tests and two embedding formulas.
-/
noncomputable section
namespace PenroseCheck
open Bundle Manifold Set MeasureTheory Filter
open JSPPenrose JSPPenrose.FixedProfileJet.ExhaustionData
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : V) 1
local notation "Form" => V → Matrix (Fin 3) (Fin 3) ℝ
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "KSpace" => (ℝ × ℝ) × V
local notation "Flat" => ℝ × V

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (d : SmoothInitialData X) (e : AsymptoticEnd X)
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

def energyDensity (p : X) : ℝ :=
  (d.scalarCurvature p + (d.intrinsicTrace d.secondFundamentalForm p)^2 -
    d.intrinsicTensorNormSq d.secondFundamentalForm p) / 2

def momentumSize (p : X) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  ‖d.intrinsicDivergence p - δ (d.intrinsicTrace d.secondFundamentalForm) p‖

omit [T2Space X] in
theorem momentum_norm : momentumSize d = d.intrinsicMomentumNorm := by
  funext p
  exact (d.intrinsicMomentumNorm_eq_dualNorm p).symm

def complete : Prop :=
  letI : EMetricSpace X := d.metricEMetricSpace
  CompleteSpace X

def decay : Prop :=
  ∃ q : ℝ, 1/2 < q ∧
    (∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ i : ℕ, i ≤ 2 → ∀ x : V, R < ‖x‖ →
      ‖iteratedFDeriv ℝ i (fun y => e.metricInCoordinates d y - 1) x‖ ≤
        C * ‖x‖ ^ (-(q+(i:ℝ)))) ∧
    (∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ i : ℕ, i ≤ 1 → ∀ x : V, R < ‖x‖ →
      ‖iteratedFDeriv ℝ i (e.tensorInCoordinates d) x‖ ≤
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
  Tendsto (energy (e.metricInCoordinates d)) atTop (𝓝 E) ∧
  ∀ i, Tendsto (momentum (e.metricInCoordinates d) (e.tensorInCoordinates d) i)
    atTop (𝓝 (P i))

def areaMin : ℝ :=
  sInf ((fun S : SmoothClosedSurface X =>
    letI : EMetricSpace X := d.metricEMetricSpace
    (Measure.euclideanHausdorffMeasure 2 : Measure X).real S.carrier) ''
    {S | ∃ K : Set X, IsCompact K ∧ (I₃).boundary X ⊆ K ∧ S.carrier ⊆ K ∧
      frontier K ⊆ S.carrier})

theorem area_formula : areaMin d = d.minimumSmoothEnclosingArea := rfl
theorem energy_formula (g : Form) : energy g = admEnergyFlux g := rfl
theorem momentum_formula (g k : Form) : momentum g k = admMomentumFlux g k := rfl

def plus {S : ClosedSurface X} (N : S.embedded.UnitNormalField d) (p : S.carrier) : ℝ :=
  N.meanCurvature p + S.embedded.tangentialTrace d p (N.value p)

def minus {S : ClosedSurface X} (N : S.embedded.UnitNormalField d) (p : S.carrier) : ℝ :=
  N.meanCurvature p - S.embedded.tangentialTrace d p (N.value p)

def marginal : Prop :=
  ∀ C : ConnectedComponents (BoundaryPoint X),
    (∀ p : BoundaryPoint X, ConnectedComponents.mk p = C →
      plus d (S:=d.boundarySurface) d.boundaryUnitNormal p = 0) ∨
    (∀ p : BoundaryPoint X, ConnectedComponents.mk p = C →
      minus d (S:=d.boundarySurface) d.boundaryUnitNormal p = 0)

def outer : Prop :=
  ∀ (S : ClosedSurface X) (R : CompactEnclosure S ((I₃).boundary X))
    (hr : closure (interior R.region) = R.region)
    (hf : frontier R.region = S.carrier)
    (hi : ∀ p : S.carrier, (I₃).IsInteriorPoint (p:X)),
    S.carrier.Nonempty → Disjoint ((I₃).boundary X) S.carrier →
    ¬ ((∀ p : S.carrier, plus d (S:=S) (R.outwardNormal d hr hf hi) p ≤ 0) ∨
       (∀ p : S.carrier, minus d (S:=S) (R.outwardNormal d hr hf hi) p ≤ 0))

omit [T2Space X] in
theorem marginal_iff : marginal d ↔ d.HasMarginalBoundary := by
  rw [d.hasMarginalBoundary_iff_component_expansions]
  simp only [marginal,plus,minus,EmbeddedSurface.UnitNormalField.nullExpansion,
    nullExpansion_future,nullExpansion_past]

omit [T2Space X] in
theorem outer_iff : outer d ↔ d.HasUniformOutermostBoundary := by
  constructor
  · rintro h ⟨S,R,hr,hf,hi,hn,hd,s,ht⟩
    apply h S R hr hf hi hn hd
    cases s with
    | future =>
      left
      simpa only [plus,EmbeddedSurface.UnitNormalField.nullExpansion,nullExpansion_future] using ht
    | past =>
      right
      simpa only [minus,EmbeddedSurface.UnitNormalField.nullExpansion,nullExpansion_past] using ht
  · intro h S R hr hf hi hn hd ht
    apply h
    refine ⟨S,R,hr,hf,hi,hn,hd,?_⟩
    rcases ht with ht | ht
    · exact ⟨.future,by simpa only [EmbeddedSurface.UnitNormalField.nullExpansion,
        nullExpansion_future,plus] using ht⟩
    · exact ⟨.past,by simpa only [EmbeddedSurface.UnitNormalField.nullExpansion,
        nullExpansion_past,minus] using ht⟩

open Robinson

def η (v w : Flat) := ⟪v.2,w.2⟫ - v.1*w.1

def flatSlice : Prop :=
  ∃ A : X → Flat, IsProperMap A ∧ Topology.IsClosedEmbedding A ∧
    ContMDiff I₃ 𝓘(ℝ, Flat) ∞ A ∧ (∀ x, Function.Injective (δ A x)) ∧
    (∀ x (v w : SpatialTangent x), d.metric.inner x v w = η (δ A x v) (δ A x w)) ∧
    ∃ n : X → Flat, ContMDiff I₃ 𝓘(ℝ, Flat) ∞ n ∧
      (∀ x, 0 < (n x).1) ∧ (∀ x, η (n x) (n x) = -1) ∧
      (∀ x (v : SpatialTangent x), η (n x) (δ A x v) = 0) ∧
      ∀ x (v w : SpatialTangent x), d.secondFundamentalForm x v w = η (δ n x v) (δ A x w)

def redshift (m : ℝ) (x : V) : ℝ := ((1 - m/(2*‖x‖))/(1 + m/(2*‖x‖)))^2

def staticMetric (m : ℝ) (x : V) (v w : V × ℝ) : ℝ :=
  (1 + m/(2*‖x‖))^4 * ⟪v.1,w.1⟫ - redshift m x * v.2 * w.2

def nullCoordinates (m : ℝ) (H : V → ℝ) (x : V) : KSpace :=
  let r := 2*m / (1 - redshift m x)
  ((-Real.exp ((r-H x)/(4*m)) * Real.sqrt (r/(2*m)-1),
    Real.exp ((r+H x)/(4*m)) * Real.sqrt (r/(2*m)-1)), ‖x‖⁻¹ • x)

def chartAtPoint (c : X → V) (p : X) : Prop :=
  ContMDiffAt I₃ 𝓘(ℝ,V) ∞ c p ∧ (mfderiv I₃ 𝓘(ℝ,V) c p).IsInvertible

/-- The map is expressed as a time graph in exterior isotropic coordinates. -/
def exteriorAt (m : ℝ) (A : X → KSpace) (p : X) : Prop :=
  ∃ (c : X → V) (H : V → ℝ) (n : V × ℝ),
    chartAtPoint c p ∧ m/2 < ‖c p‖ ∧ ContDiffAt ℝ ∞ H (c p) ∧
    A =ᶠ[𝓝 p] nullCoordinates m H ∘ c ∧
    0 < n.2 ∧ staticMetric m (c p) n n = -1 ∧
    (∀ v : V, staticMetric m (c p) n (v, fderiv ℝ H (c p) v) = 0) ∧
    ∀ v w : SpatialTangent p,
      let u := mfderiv I₃ 𝓘(ℝ,V) c p v
      let t := mfderiv I₃ 𝓘(ℝ,V) c p w
      let G := fun y : V => (y,H y)
      d.metric.inner p v w =
        staticMetric m (c p) (fderiv ℝ G (c p) u) (fderiv ℝ G (c p) t) ∧
      d.secondFundamentalForm p v w =
        -staticMetric m (c p) n (SchwarzschildGraph.graphAcceleration m H (c p) u t)

omit [T2Space X] in
theorem pullback_exterior {m : ℝ} {A : X → KSpace} (h : Patch.Realizes d m A)
    {p : X} (hp : p ∈ (I₃).interior X) : exteriorAt d m A p := by
  obtain ⟨c,H,hc,hx,hs,ht,he,hg⟩ := h.interior p hp
  obtain ⟨hf,hu,ho⟩ := SchwarzschildGraph.future_unit_normal h.mass hx ht
  exact ⟨c,H,SchwarzschildGraph.unitNormal m H (c p),⟨hc.reg,hc.invertible⟩,
    hx,hs,he,hf,hu,ho,hg⟩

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
    ∀ v w : SpatialTangent p,
      let u := mfderiv I₃ 𝓘(ℝ,V) c p v
      let t := mfderiv I₃ 𝓘(ℝ,V) c p w
      let B := bend m G (c p) n
      d.metric.inner p v w =
        horizonMetric m (fderiv ℝ G (c p) u) (fderiv ℝ G (c p) t) ∧
      d.secondFundamentalForm p v w = (B u + B t - B (u+t))/4

omit [T2Space X] in
theorem pullback_horizon {m : ℝ} {A : X → KSpace} (h : Patch.Realizes d m A)
    {p : X} (hp : p ∈ (I₃).boundary X) : horizonAt d m A p := by
  obtain ⟨⟨hu,hv,hz,ha⟩,c,G,n,hc,hs,he,hi,hn,hg⟩ := h.boundary p hp
  exact ⟨hu,hv,hz,ha,c,G,n,⟨hc.reg,hc.invertible⟩,hs,he,hi,hn.future.1,hn.future.2,
    hn.time,hn.sphere,hn.normal,hn.angular,hg⟩

def positiveSlice (m : ℝ) : Prop :=
  0 < m ∧ ∃ A : X → KSpace,
    IsProperMap A ∧ Topology.IsClosedEmbedding A ∧ ContMDiff I₃ 𝓘(ℝ,KSpace) ∞ A ∧
    (∀ p, Function.Injective (mfderiv I₃ 𝓘(ℝ,KSpace) A p)) ∧
    (∀ p ∈ (I₃).interior X, (A p).1.1 < 0 ∧ 0 < (A p).1.2 ∧ ‖(A p).2‖ = 1) ∧
    (∀ p ∈ (I₃).interior X, exteriorAt d m A p) ∧
    (∀ p ∈ (I₃).boundary X, horizonAt d m A p) ∧
    ∀ p ∈ (I₃).interior X, ∃ b r : ℝ, ∀ v : SpatialTangent p,
      let w := δ A p v
      d.metric.inner p v v = -b * w.1.1 * w.1.2 + r^2 * ‖w.2‖^2

def induces (m : ℝ) : Prop := (m = 0 ∧ flatSlice d) ∨ positiveSlice d m

omit [T2Space X] in
theorem positive_case {m : ℝ} {A : X → KSpace} (h : Patch.Realizes d m A) :
    positiveSlice d m := by
  refine ⟨h.mass,A,h.proper,h.embedding,h.regular,h.immersion,h.region,
    fun _ hx => pullback_exterior d h hx,fun _ hx => pullback_horizon d h hx,?_⟩
  intro p hp
  obtain ⟨s,hs⟩ := SchwarzExample.Polar.exterior_spacelike h.mass (h.interior p hp)
  exact ⟨16*m^2 / SchwarzschildGraph.horizonFactor s ^ 2, SchwarzschildGraph.radiusOfNorm m s,hs⟩

omit [T2Space X] in
theorem original_data {m : ℝ} (h : SchwarzschildRealization d m) : induces d m := by
  rcases h with ⟨hm,A,h⟩ | ⟨A,h⟩
  · exact Or.inl ⟨hm,A,h.proper,h.embedding,h.regular,h.immersion,h.induced,h.normal⟩
  · exact Or.inr (positive_case d h)

/-- A chart off a nonempty compact core suffices. In particular no
separate end-count premise is needed when the horizon is nonempty. -/
def Intended [ConnectedSpace X] : Prop :=
  e.compactSet.Nonempty → complete d → decay d e →
  Integrable (energyDensity d) d.volume → Integrable (momentumSize d) d.volume →
  (∀ p, momentumSize d p ≤ energyDensity d p) → marginal d → outer d →
  (∃ E P, fluxes d e E P) ∧ ∀ E P, fluxes d e E P →
    ‖P‖ ≤ E ∧ Real.sqrt (areaMin d / (16 * Real.pi)) ≤ mass E P ∧
    (mass E P = Real.sqrt (areaMin d / (16 * Real.pi)) → induces d (mass E P))

theorem connected [ConnectedSpace X] : Intended d e := by
  intro hk hc hd hμ hJ hdec hm ho
  rw [momentum_norm] at hJ hdec
  have hi : d.HasIntegrableConstraints := ⟨hμ,hJ⟩
  have hD : d.SatisfiesDominantEnergyCondition := hdec
  have h₁ := (e.hasOneEnd_iff_compactSet_nonempty d hd).mpr hk
  obtain ⟨⟨q⟩,h⟩ := spacetime_penrose_global_sign d e h₁ hc hd hi hD
    ((marginal_iff d).mp hm) ((outer_iff d).mp ho)
  refine ⟨⟨q.energy,q.momentum,q.energy_limit,q.momentum_limit⟩,?_⟩
  intro E P hq
  obtain ⟨hca,hb,hr⟩ := h ⟨E,P,hq.1,hq.2⟩
  exact ⟨hca,hb,fun he => original_data d (hr he)⟩

example [ConnectedSpace X] : Intended d e := connected d e

/-- A direct nonempty-boundary bridge with the strict energy bound and
the horizon metric and normal conditions in the conclusion. -/
theorem horizon [ConnectedSpace X] (hb : ((I₃).boundary X).Nonempty)
    (hc : complete d) (hd : decay d e)
    (hμ : Integrable (energyDensity d) d.volume)
    (hJ : Integrable (momentumSize d) d.volume)
    (hdec : ∀ p, momentumSize d p ≤ energyDensity d p)
    (hm : marginal d) (ho : outer d) :
    (∃ E P, fluxes d e E P) ∧ ∀ E P, fluxes d e E P →
      ‖P‖ < E ∧ Real.sqrt (areaMin d / (16 * Real.pi)) ≤ mass E P ∧
      (mass E P = Real.sqrt (areaMin d / (16 * Real.pi)) → positiveSlice d (mass E P)) := by
  rw [momentum_norm] at hJ hdec
  obtain ⟨⟨q⟩,h⟩ := spacetime_penrose_with_horizon d e hb hc hd ⟨hμ,hJ⟩ hdec
    ((marginal_iff d).mp hm) ((outer_iff d).mp ho)
  refine ⟨⟨q.energy,q.momentum,q.energy_limit,q.momentum_limit⟩,?_⟩
  intro E P hq
  obtain ⟨hca,hbnd,hr⟩ := h ⟨E,P,hq.1,hq.2⟩
  refine ⟨hca,hbnd,fun he => ?_⟩
  obtain ⟨A,hA⟩ := hr he
  exact positive_case d hA

omit [T2Space X] in
theorem positive_map {m : ℝ} (hs : positiveSlice d m) : AdmitsSpacelikeDoubleNullMap X := by
  obtain ⟨_,A,_,_,hr,_,hu,_,_,hg⟩ := hs
  refine ⟨A,fun p hp => ⟨hr.mdifferentiable (by simp) p,(hu p hp).2.2,?_⟩⟩
  obtain ⟨b,r,h⟩ := hg p hp
  exact ⟨b,r,fun v hv => (d.metric.pos p v hv).trans_eq (h v)⟩

/-- Explicit counterexample if a separate compact component is allowed.
The obstruction discards the exterior restriction and the second tensor. -/
theorem disconnected :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold I₃ ∞ M)
      (g : SmoothInitialData M) (a : AsymptoticEnd M) (E : ℝ) (P : V),
      ¬ ConnectedSpace M ∧ HasOneEnd M ∧ ((I₃).boundary M).Nonempty ∧
      complete g ∧ decay g a ∧ Integrable (energyDensity g) g.volume ∧
      Integrable (momentumSize g) g.volume ∧ (∀ p, momentumSize g p ≤ energyDensity g p) ∧
      marginal g ∧ outer g ∧ g.HasOutermostBoundary ∧ fluxes g a E P ∧
      E = 2 ∧ P = 0 ∧ mass E P = 2 ∧ areaMin g = 64 * Real.pi ∧
      mass E P = Real.sqrt (areaMin g / (16 * Real.pi)) ∧
      ¬ AdmitsSpacelikeDoubleNullMap M ∧ ¬ induces g (mass E P) := by
  obtain ⟨M,t,hT,c,s,g,a,q,he,hb,hc,hd,hi,hdec,hm,ho,hu,_,_,hE,hP,hM,harea,heq,hn,_,hnull⟩ :=
    spacetime_penrose_disconnected
  refine ⟨M,t,hT,c,s,g,a,q.energy,q.momentum,hn,he,hb,hc,hd,hi.1,?_,?_,
    (marginal_iff g).mpr hm,(outer_iff g).mpr hu,ho,⟨q.energy_limit,q.momentum_limit⟩,
    hE,hP,hM,harea,heq,hnull,?_⟩
  · rw [momentum_norm]
    exact hi.2
  · rw [momentum_norm]
    exact hdec
  · rintro (⟨hz,_⟩ | hs)
    · change q.mass = 0 at hz
      linarith
    · exact hnull (positive_map g hs)


end PenroseCheck
