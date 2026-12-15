import JSPPenrose.MathlibChallenge
import JSPPenrose.StatementAudit
import Horizon

/-!
# From the project to the standalone mathlib statement

The two specifications are kept in separate modules. This file alone
constructs the correspondence and checks the final implication.
-/
noncomputable section
namespace PenroseComparison
open Bundle Manifold Set Filter MeasureTheory
open PenroseSpec JSPPenrose JSPPenrose.FixedProfileJet.ExhaustionData
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓡∂ 3
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X] (d : PenroseSpec.Data X) (e : EndChart X)

def pack : SmoothInitialData X := ⟨d.g,d.k,d.symm,d.smooth,d.compact⟩

def chart : AsymptoticEnd X :=
  ⟨e.K,e.compact,e.contains,e.R,e.positive,e.c,e.domain,e.image,e.smooth,e.inverse⟩

theorem scalar_identity (p : X) : scalar d p = (pack d).scalarCurvature p := by
  let : RiemannianBundle (PenroseSpec.T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  exact ((pack d).scalarCurvature_eq_sum p (stdOrthonormalBasis ℝ (PenroseSpec.T p))).symm

theorem contraction_identity (p : X) : normKsq d p = (pack d).intrinsicTensorNormSq d.k p := by
  let : RiemannianBundle (PenroseSpec.T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  exact ((pack d).intrinsicTensorNormSq_eq_sum d.k p
    (stdOrthonormalBasis ℝ (PenroseSpec.T p))).symm

theorem rho : PenroseSpec.energyDensity d = (pack d).intrinsicEnergyDensity := by
  funext p
  unfold PenroseSpec.energyDensity
  rw [scalar_identity,contraction_identity]
  rfl

theorem div_identity (p : X) (w : PenroseSpec.T p) :
    current d p w = (pack d).momentumCovector p w := by
  let : RiemannianBundle (PenroseSpec.T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  rw [(pack d).momentumCovector_apply,
    (pack d).intrinsicDivergence_eq_sum p (stdOrthonormalBasis ℝ (PenroseSpec.T p)) w]
  rfl

theorem current_norm : PenroseSpec.momentumNorm d = (pack d).intrinsicMomentumNorm := by
  funext p
  let : RiemannianBundle (PenroseSpec.T : X → Type _) := ⟨d.g.toRiemannianMetric⟩
  unfold PenroseSpec.momentumNorm SmoothInitialData.intrinsicMomentumNorm
  rw [(pack d).intrinsicMomentumNormSq_eq_sum p
    (stdOrthonormalBasis ℝ (PenroseSpec.T p))]
  simp only [div_identity]

theorem decay_iff : decay d e ↔ (chart e).HasRequiredDecay (pack d) := Iff.rfl

theorem charges_iff (E : ℝ) (P : V) : fluxes d e E P ↔
    PenroseCheck.fluxes (pack d) (chart e) E P := Iff.rfl

theorem same_realization (m : ℝ) :
    PenroseCheck.induces (pack d) m ↔ PenroseSpec.induces d m := Iff.rfl

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

theorem volume_eq : dVol d = (pack d).volume := rfl

theorem area_eq : areaMin d = (pack d).minimumSmoothEnclosingArea := by
  rw [← PenroseCheck.area_formula]
  unfold areaMin PenroseCheck.areaMin
  apply congrArg sInf
  ext x
  constructor
  · rintro ⟨S,⟨⟨a,b,hc,hs,hi⟩,hk⟩,hx⟩
    let Z : SmoothClosedSurface X :=
      { carrier := S, chartedSpace := a, isManifold := b, inclusion_smooth := hs,
        differential_injective := hi, isCompact := hc }
    exact ⟨Z,hk,hx⟩
  · rintro ⟨S,hk,hx⟩
    exact ⟨S.carrier,⟨⟨S.chartedSpace,S.isManifold,S.isCompact,S.inclusion_smooth,
      S.differential_injective⟩,hk⟩,hx⟩

omit [T2Space X] in
theorem is_surface (S : ClosedSurface X) : surface S.carrier := by
  exact ⟨S.isCompact,S.toSmoothClosedSurface.inclusion_smooth,
    S.toSmoothClosedSurface.differential_injective⟩

omit [T2Space X] in
theorem normal_germs (S : ClosedSurface X) (n : S.embedded.UnitNormalField (pack d)) :
    normals d S.carrier n.extension := by
  intro p
  refine ⟨n.extension_smooth p,?_,?_⟩
  · filter_upwards [n.extension_agrees p] with q hq
    exact hq.trans (n.extension_value q).symm
  · change S.embedded.IsUnitNormalAt (pack d) p (n.extension p (S.embedded.map p))
    rw [n.extension_value]
    exact n.isUnitNormal p

omit [T2Space X] in
theorem mean_eq (S : ClosedSurface X) (n : S.embedded.UnitNormalField (pack d))
    (p : S.carrier) : PenroseSpec.mean d (n.extension p) p.val = n.meanCurvature p :=
  (S.embedded.meanCurvature_eq (pack d) (n.extension p) p).symm

omit [T2Space X] in
theorem trace_eq (S : ClosedSurface X) (n : S.embedded.UnitNormalField (pack d))
    (p : S.carrier) : surfaceTrace d (n.extension p) p.val =
      S.embedded.tangentialTrace (pack d) p (n.value p) := by
  rw [S.embedded.tangentialTrace_eq, ← n.extension_value p]
  rfl

omit [T2Space X] in
theorem marginal_boundary (hm : marginal d) : (pack d).HasMarginalBoundary := by
  apply (PenroseCheck.marginal_iff (pack d)).mp
  intro C
  let S := (pack d).boundarySurface
  let n := (pack d).boundaryUnitNormal
  have h := hm S.smoothEmbedding n.extension (normal_germs d S n) C
  rcases h with h | h
  · left
    intro p hp
    have h1 := h p hp
    exact (congrArg₂ (· + ·) (mean_eq d S n p) (trace_eq d S n p)).symm.trans h1
  · right
    intro p hp
    have h1 := h p hp
    exact (congrArg₂ (· - ·) (mean_eq d S n p) (trace_eq d S n p)).symm.trans h1

omit [T2Space X] in
theorem double_impossible (ho : noDouble d) :
    ¬ Robinson.Cuts.DoubleEnclosure (pack d) (chart e) := by
  rintro ⟨S,R,hS,hi,hzero⟩
  let n := R.outwardNormal (pack d)
  apply ho S.carrier (is_surface S) hS hi R.region R.isCompact R.boundary_subset R.regular
    R.frontier_eq R.exterior_connected n.extension (normal_germs d S n)
  intro p
  rw [mean_eq d S n p,trace_eq d S n p]
  have hf := hzero .future p
  have hp := hzero .past p
  simp only [EmbeddedSurface.UnitNormalField.nullExpansion,
    nullExpansion_future,nullExpansion_past] at hf hp
  change n.meanCurvature p + S.embedded.tangentialTrace (pack d) p (n.value p) = 0 at hf
  change n.meanCurvature p - S.embedded.tangentialTrace (pack d) p (n.value p) = 0 at hp
  constructor <;> linarith

/-- No project-specific hypothesis is part of the statement. -/
theorem connected : PenroseSpec.Challenge.{u} := by
  intro M t h₂ hconn c s data a hcore hc hd hμ hJ hdec hm
  rw [rho,volume_eq] at hμ
  rw [current_norm,volume_eq] at hJ
  rw [current_norm,rho] at hdec
  have hdecay := (decay_iff data a).mp hd
  have h₁ := ((chart a).hasOneEnd_iff_compactSet_nonempty (pack data) hdecay).mpr hcore
  obtain ⟨⟨q⟩,proof⟩ := JSPPenrose.spacetime_penrose_marginal (pack data) (chart a)
    h₁ hc hdecay ⟨hμ,hJ⟩ hdec (marginal_boundary data hm)
  unfold PenroseSpec.Result
  rw [area_eq]
  refine ⟨⟨q.energy,q.momentum,(charges_iff data a _ _).mpr
    ⟨q.energy_limit,q.momentum_limit⟩⟩,?_⟩
  intro E P hp
  have hf := (charges_iff data a E P).mp hp
  obtain ⟨hcau,hb,hr⟩ := proof ⟨E,P,hf.1,hf.2⟩
  refine ⟨hcau,hb,?_⟩
  intro he ho
  apply (same_realization data _).mp
  apply PenroseCheck.original_data
  rcases hr he (double_impossible data a ho) with hz | ⟨A,hA,_⟩
  · exact Or.inl hz
  · exact Or.inr ⟨A,hA⟩

example : PenroseSpec.Challenge.{u} := connected

open SchwarzExample

omit [T2Space X] in
theorem away (h : PenroseSpec.outer d false) :
    (pack d).HasUniformOutermostBoundary := by
  apply (PenroseCheck.outer_iff (pack d)).mp
  intro S R hr hf hi hn hd
  let n := R.outwardNormal (pack d) hr hf hi
  have hout : outward R.region S.carrier n.extension := by
    intro p f hs hm
    have hv : n.extension p p.val = n.value p := n.extension_value p
    rw [hv]
    exact outward_nonneg_at_max (pack d) R hr hf hi p hs hm
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h S.carrier S.isCompact S.smoothEmbedding hn hd
    R.region R.isCompact R.boundary_subset R.surface_subset hr hf n.extension
    (normal_germs d S n) hout
  rintro (ht | ht)
  · change 0 < PenroseSpec.mean d (n.extension p) p.val + surfaceTrace d (n.extension p) p.val at hp
    rw [mean_eq d S n p,trace_eq d S n p] at hp
    exact hp.not_ge (ht p)
  · change 0 < PenroseSpec.mean d (n.extension q) q.val - surfaceTrace d (n.extension q) q.val at hq
    rw [mean_eq d S n q,trace_eq d S n q] at hq
    exact hq.not_ge (ht q)

/-- The same assumptions with the actual weak outermost test. -/
theorem original : PenroseSpec.Original.{u} := by
  rintro M t h₂ hconn c s data a ⟨h₁,hc,hd,hμ,hJ,hdec,hm,ho⟩
  rw [rho,volume_eq] at hμ
  rw [current_norm,volume_eq] at hJ
  rw [current_norm,rho] at hdec
  obtain ⟨⟨q⟩,proof⟩ := JSPPenrose.spacetime_penrose_global_sign (pack data) (chart a)
    h₁ hc ((decay_iff data a).mp hd) ⟨hμ,hJ⟩ hdec (marginal_boundary data hm) (away data ho)
  unfold PenroseSpec.conclusion
  rw [area_eq]
  refine ⟨⟨q.energy,q.momentum,(charges_iff data a _ _).mpr
    ⟨q.energy_limit,q.momentum_limit⟩⟩,?_⟩
  intro E P hp
  have hf := (charges_iff data a E P).mp hp
  obtain ⟨hcau,hb,hr⟩ := proof ⟨E,P,hf.1,hf.2⟩
  exact ⟨hcau,hb,fun he => (same_realization data _).mp
    (PenroseCheck.original_data _ (hr he))⟩

example : PenroseSpec.Original.{u} := original

def asData (D : SmoothInitialData X) : PenroseSpec.Data X :=
  ⟨D.metric,D.secondFundamentalForm,D.tensor_symmetric,D.tensor_smooth,D.compact_boundary⟩

def asChart (a : AsymptoticEnd X) : EndChart X :=
  ⟨a.compactSet,a.compactSet_isCompact,a.boundary_subset,a.radius,a.radius_pos,a.chart,
    a.chart_source,a.chart_target,a.chart_smooth,a.inverse_smooth⟩

variable (B : SchwarzExample.Base X)

def unit (S : ClosedSurface X) (N : S.carrier → PenroseSpec.Field X)
    (h : normals (asData B.d) S.carrier N) : S.embedded.UnitNormalField B.d :=
  ⟨fun p => N p p.val,fun p => (h p).2.2,fun p => ⟨N p,(h p).1,(h p).2.1⟩⟩

omit [T2Space X] in
theorem measure_mean (S : ClosedSurface X) (N : S.carrier → PenroseSpec.Field X)
    (h : normals (asData B.d) S.carrier N) (p : S.carrier) :
    PenroseSpec.mean (asData B.d) (N p) p.val = (unit B S N h).meanCurvature p := by
  rw [(unit B S N h).meanCurvature_eq_of_extension p (N p)
    ((h p).1.mdifferentiableAt (by simp)) (h p).2.1]
  exact (S.embedded.meanCurvature_eq B.d (N p) p).symm

omit [T2Space X] in
theorem spatial_zero (N : PenroseSpec.Field X) (p : X) :
    surfaceTrace (asData B.d) N p = 0 := by
  change B.d.intrinsicTrace B.d.secondFundamentalForm p -
    B.d.secondFundamentalForm p (N p) (N p) = 0
  rw [show B.d.intrinsicTrace B.d.secondFundamentalForm p = 0 from zero_tensor_trace B.K p, B.K]
  simp

theorem model_marginal : marginal (asData B.d) := by
  intro a b hs N hN C
  let S : ClosedSurface X :=
    { carrier := (I₃).boundary X, chartedSpace := a, isManifold := b,
      smoothEmbedding := hs, isCompact := B.d.compact_boundary }
  left
  intro p _
  rw [spatial_zero]
  exact (add_zero _).trans ((measure_mean B S N hN p).trans
    (B.meanZero (unit B S N hN) (fun z => z.property) p))

theorem model_outer (strong : Bool) : outer (asData B.d) strong := by
  intro S a b hc hs _ hd K hk hb hi hr hf N hN ho
  let Z : ClosedSurface X :=
    { carrier := S, chartedSpace := a, isManifold := b, smoothEmbedding := hs, isCompact := hc }
  let R : CompactEnclosure Z ((I₃).boundary X) := ⟨K,hk,hb,hi,hf.subset⟩
  obtain ⟨z,hc',hr',hm⟩ := B.maximum R hd
  have hl : IsLocalMax (B.f ∘ Z.embedded.map) z :=
    Eventually.of_forall (fun t => hm _ (hi t.property))
  have hn := ho z B.f (B.fReg.mdifferentiable (by simp) _) (fun {_} h => hm _ h)
  have hpos : 0 < PenroseSpec.mean (asData B.d) (N z) z.val :=
    (measure_mean B Z N hN z).symm ▸ B.strictAtMax (unit B Z N hN) hc' hr' hl hn
  have t := spatial_zero B (N z) z.val
  have hp : 0 < PenroseSpec.mean (asData B.d) (N z) z.val + surfaceTrace (asData B.d) (N z) z.val :=
    by rw [t,add_zero]; exact hpos
  have hq : 0 < PenroseSpec.mean (asData B.d) (N z) z.val - surfaceTrace (asData B.d) (N z) z.val :=
    by rw [t,sub_zero]; exact hpos
  cases strong
  · exact ⟨⟨z,hp⟩,⟨z,hq⟩⟩
  · exact ⟨z,hp,hq⟩

theorem test_model (he : HasOneEnd X) :
    testCase (asData B.d) (asChart B.e) := by
  obtain ⟨q,hE,hP⟩ := B.charges
  have hf : fluxes (asData B.d) (asChart B.e) q.energy q.momentum :=
    ⟨q.energy_limit,q.momentum_limit⟩
  rw [hE,hP] at hf
  have hm : PenroseSpec.mass 2 0 = 2 := by
    have heq : PenroseSpec.mass q.energy q.momentum = 2 := (B.mass_two q).2.2
    rwa [hE,hP] at heq
  have ha : areaMin (asData B.d) = 64 * Real.pi :=
    (area_eq (asData B.d)).trans B.area_eq
  unfold testCase assumptions
  rw [rho,current_norm,volume_eq]
  exact ⟨⟨he,B.complete,B.decay,B.integrable.1,B.integrable.2,B.dominant,
      model_marginal B,model_outer B false⟩,model_outer B true,B.horizon,B.K,
    fun p => ⟨B.mu p,B.j p⟩,hf,hm,ha,by rw [hm,ha]; exact Base.radius_eq.symm⟩

theorem sharp : PenroseSpec.Sharp := by
  obtain ⟨M,t,h₂,hconn,c,s,B,_,he⟩ := Solid.scope
  obtain ⟨q,_,_⟩ := B.charges
  obtain ⟨_,_,A,hA⟩ := B.sharp q
  rw [(B.mass_two q).2.2] at hA
  exact ⟨M,t,h₂,hconn,c,s,asData B.d,asChart B.e,test_model B he,
    PenroseCheck.positive_case B.d hA⟩

theorem disconnected : PenroseSpec.Disconnected := by
  obtain ⟨M,t,h₂,c,s,B,he,hn,_,hc,hk⟩ := Joined.scope
  have ht := test_model B he
  have hnull : ¬ doubleNull M := by
    rintro ⟨A,hA⟩
    have hi : B.Cᶜ ⊆ (I₃).interior M := by
      intro p hp
      exact ((I₃).isInteriorPoint_iff_not_isBoundaryPoint p).mpr fun hb =>
        hp ((B.onBoundary p).mp hb).1
    exact NullRank.no_compact_spacelike hk B.clopen.isClosed.isOpen_compl hc.nonempty hi
      (A:=A) (fun p hp => (hA p (hi hp)).1) (fun p hp => (hA p (hi hp)).2.1)
      (fun p hp => (hA p (hi hp)).2.2)
  have hbad : ¬ PenroseSpec.induces (asData B.d) 2 := by
    rintro (⟨hz,_⟩ | hm)
    · norm_num at hz
    · exact hnull (PenroseCheck.positive_map B.d hm)
  refine ⟨M,t,h₂,c,s,asData B.d,asChart B.e,hn,ht,hnull,hbad,?_⟩
  intro h
  obtain ⟨_,_,_,_,_,hf,hm,_,heq⟩ := ht
  have ha := (h.2 2 0 hf).2.2 heq
  rw [hm] at ha
  exact hbad ha

end PenroseComparison
