import JSPPenrose.TubeTimeProduct
import JSPPenrose.NormalCollarStripCutoff

/-! Realize any prescribed parameter width inside an arbitrary open neighborhood of the front. -/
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






variable {T : FaceTube X} {P : FaceProfile X σ D η}
    {d l u scale m : ℝ} {ha : -T.width < a} {hb : b < T.width}

variable {ε C : ℝ}

variable {result : SmoothInitialData M}

open EmbeddedSurface.UnitNormalField

variable {W Δ : ℝ} {Ω : Set M}
set_option maxHeartbeats 390000

variable {v : ℝ} {hv : 0 < v}

variable {V : Set M} {R : ℝ}

theorem FaceTube.bend_small (T : FaceTube X) (ho : IsOpen V) (hV : Set.range Y.map ⊆ V) :
    ∃ v > (0 : ℝ), ∀ t z, (timeBend v t,z) ∈ T.chart.source ∧
      T.chart (timeBend v t,z) ∈ V := by
  let U := T.chart.source ∩ T.chart ⁻¹' V
  have hU : IsOpen U :=
    T.chart.continuousOn.isOpen_inter_preimage T.chart.open_source ho
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set S) ⊆ U := by
    rintro ⟨a,z⟩ ⟨ha,_⟩
    obtain rfl : a = 0 := ha
    exact ⟨T.zero_mem z,hV ⟨z,(T.zero z).symm⟩⟩
  obtain ⟨U₁,U₂,h₁,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hs
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (h₁.mem_nhds (hu (mem_singleton 0)))
  have hπ := Real.pi_div_two_pos
  have hp := div_pos hd hπ
  refine ⟨_,hp,fun t z => hsub (show (timeBend (d/(Real.pi/2)) t,z) ∈ U₁ ×ˢ U₂ from
    ⟨hD ?_,hv (mem_univ z)⟩)⟩
  rw [mem_ball,Real.dist_eq,sub_zero]
  exact timeBend_small hp (div_mul_cancel₀ d hπ.ne').le _

def FaceTube.bent (T : FaceTube X) (hv : 0 < v) (hW : 0 < W)
    (h : ∀ t z, (timeBend v t,z) ∈ T.chart.source) : FaceTube X where
  width := W
  positive := hW
  chart := ((timeStripMap v hv).trans T.chart).restrOpen
    (Ioo (-W) W ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
  source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun p _ => ⟨⟨mem_univ _,mem_univ _⟩,h p.1 p.2⟩)
  zero z := by
    change T.chart (timeBend v 0,z) = _
    rw [timeBend_zero,T.zero]
  forward := by
    have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
        ((timeStripMap v hv).trans T.chart) ((timeStripMap v hv).trans T.chart).source :=
      T.forward.comp (timeStripMap_fwd.mono fun _ h => h.1) (fun _ h => h.2)
    exact hf.mono (fun _ h => h.1)
  backward := by
    have hb : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        ((timeStripMap v hv).trans T.chart).symm ((timeStripMap v hv).trans T.chart).target :=
      timeStripMap_back.comp (T.backward.mono fun _ h => h.1) (fun _ h => h.2)
    exact hb.mono (fun _ h => h.1)
  interior := fun _ h => T.interior h.1.1
  velocity := T.bend_velocity hv

theorem SearchFace.adapted_tube [T2Space M] [SigmaCompactSpace M] [Nonempty S]
    (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) (hR : 0 < R)
    (ho : IsOpen V) (hV : Set.range Y.map ⊆ V) :
    ∃ T : FaceTube (unshift N), R < T.width ∧ closedStrip T.chart R ⊆ V := by
  obtain ⟨T⟩ := h.tube hs
  obtain ⟨v,hv,ht⟩ := T.bend_small ho hV
  refine ⟨T.bent hv (add_pos hR zero_lt_one) (fun t z => (ht t z).1),
    lt_add_one R,?_⟩
  rintro _ ⟨⟨t,z⟩,_,rfl⟩
  exact (ht t z).2

end JSPPenrose.FixedProfileJet.ExhaustionData
