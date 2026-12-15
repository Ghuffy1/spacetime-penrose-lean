import JSPPenrose.MomentumFluxIntegral

/-! Equality of ADM charges supplies all linear matching conditions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {A H : Field} {σ : ℝ}
variable {G L : Field} {m : ℝ} {p : E}

structure Charged (A H : Field) (m : ℝ) (p : E) : Prop where
  flat : ∃ σ, DecayPair A H σ
  sources : TailConstraints A H
  energy : Tendsto (admEnergyFlux (toTensor (restore A))) atTop (𝓝 m)
  momentum : ∀ i, Tendsto (admMomentumFlux (toTensor (restore A)) (toTensor H) i)
    atTop (𝓝 (p i))

theorem Charged.total_scalar (h : Charged A H m p) :
    Integrable (linearScalar A) ∧ (∫ z, linearScalar A z) = m * (16 * Real.pi) := by
  obtain ⟨σ,d⟩ := h.flat
  have hi := d.scalar_integrable h.sources
  exact ⟨hi,(div_eq_iff (by positivity : 16 * Real.pi ≠ 0)).mp
    (tendsto_nhds_unique (energy_integral_limit d.metric hi) h.energy)⟩

theorem Charged.total_vector (h : Charged A H m p) (i : I) :
    Integrable (linearMomentum H i) ∧ (∫ z, linearMomentum H i z) = p i * (8 * Real.pi) := by
  obtain ⟨σ,d⟩ := h.flat
  have hi := d.vector_integrable h.sources i
  exact ⟨hi,(div_eq_iff (by positivity : 8 * Real.pi ≠ 0)).mp
    (tendsto_nhds_unique (d.momentum_integral_limit i hi) (h.momentum i))⟩

theorem Charged.matching (h : Charged A H m p) (g : Charged G L m p) :
    Matched (A-G) (H-L) := by
  obtain ⟨_,hu⟩ := h.flat
  obtain ⟨_,hv⟩ := g.flat
  have hs : linearScalar (A-G) = fun x => linearScalar A x - linearScalar G x :=
    funext (linearScalar_sub hu.metric hv.metric)
  have hk (i : I) : linearMomentum (H-L) i =
      fun x => linearMomentum H i x - linearMomentum L i x :=
    funext (linearMomentum_sub hu.tensor hv.tensor i)
  refine ⟨hu.metric.minus hv.metric,hu.tensor.minus hv.tensor,hu.symmK.minus hv.symmK,
    ?_,?_,?_,?_⟩
  · rw [hs]
    exact h.total_scalar.1.sub g.total_scalar.1
  · intro i
    rw [hk]
    exact (h.total_vector i).1.sub (g.total_vector i).1
  · rw [hs,integral_sub h.total_scalar.1 g.total_scalar.1,h.total_scalar.2,
      g.total_scalar.2,sub_self]
  · intro i
    rw [hk,integral_sub (h.total_vector i).1 (g.total_vector i).1,(h.total_vector i).2,
      (g.total_vector i).2,sub_self]

theorem Charged.splice (h : Charged A H m p) (g : Charged G L m p)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∃ g k, Splice A G H L r ε η g k := by
  obtain ⟨_,hu⟩ := h.flat
  obtain ⟨_,hv⟩ := g.flat
  exact hu.splice hv (h.matching g) hε hη

end JSPPenrose.RestCorrection
