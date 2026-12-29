import CriticalFK.P229Flags
import IGBlueprint.Lib.N78_MyeUni
import CriticalFK.P131Data
import IGBlueprint.Lib.N79_1Standard

/-! P229: a cut sample with continuous paths is determined by countably many numbers, as far
as its readout goes. So an almost sure property of samples, measurable or not, contains a
measurable set of full measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05

abbrev Code := MarkedD × (ℚ≥0 → ℂ) × (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) × (ℕ → Option (ℝ≥0 × ℝ≥0))

instance code_std : StandardBorelSpace Code := by
  have h1 : StandardBorelSpace MarkedD := StandardBorelSpace.prod
  have h2 : StandardBorelSpace (ℕ → Option (ℝ≥0 × ℝ≥0)) := StandardBorelSpace.pi_countable
  have h3 : StandardBorelSpace (ℚ≥0 → ℝ) := StandardBorelSpace.pi_countable
  have h4 : StandardBorelSpace (ℚ≥0 → ℂ) := StandardBorelSpace.pi_countable
  have h5 : StandardBorelSpace ((ℚ≥0 → ℝ) × (ℕ → Option (ℝ≥0 × ℝ≥0))) := StandardBorelSpace.prod
  have h6 : StandardBorelSpace ((ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) × (ℕ → Option (ℝ≥0 × ℝ≥0))) :=
    StandardBorelSpace.prod
  have h7 : StandardBorelSpace ((ℚ≥0 → ℂ) × (ℚ≥0 → ℝ) × (ℚ≥0 → ℝ) × (ℕ → Option (ℝ≥0 × ℝ≥0))) :=
    StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def code (p : S07.CutSample) : Code :=
  (p.1, fun q => p.2.full (q : ℝ≥0), fun q => p.2.driver (q : ℝ≥0),
    fun q => p.2.force (q : ℝ≥0), p.2.excursion)

theorem measurable_code : Measurable code := by
  have hg : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  have h2 := hg.comp (measurable_snd : Measurable (Prod.snd : S07.CutSample → Geometry))
  refine measurable_fst.prodMk ((Measurable.of_eval fun q => ?_).prodMk
    ((Measurable.of_eval fun q => ?_).prodMk ((Measurable.of_eval fun q => ?_).prodMk ?_)))
  · exact (measurable_pi_apply _).comp h2.fst
  · exact (measurable_pi_apply _).comp h2.snd.snd.fst
  · exact (measurable_pi_apply _).comp h2.snd.snd.snd.fst
  · exact h2.snd.snd.snd.snd.snd.snd.fst

theorem dense_rat {E : Type*} [TopologicalSpace E] [T2Space E] {f h : ℝ≥0 → E}
    (hf : Continuous f) (hh : Continuous h) (e : ∀ q : ℚ≥0, f (q : ℝ≥0) = h (q : ℝ≥0)) : f = h := by
  have hd : DenseRange (fun q : ℚ≥0 => (q : ℝ≥0)) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := P164.rat_between hab
    exact ⟨_, ⟨q, rfl⟩, h1, h2⟩
  exact hd.equalizer hf hh (funext e)

/-- The fields which the readout reads. -/
theorem readout_core (d : MarkedD) {g g' : Geometry} (h1 : g.full = g'.full)
    (h2 : g.driver = g'.driver) (h3 : g.force = g'.force) (h4 : g.excursion = g'.excursion) :
    S07.cutReadout 2 (d, g) = S07.cutReadout 2 (d, g') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := g
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := g'
  dsimp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  rfl

theorem readout_of_code {p p' : S07.CutSample} (h : code p = code p')
    (h1 : Continuous p.2.full ∧ Continuous p.2.driver ∧ Continuous p.2.force)
    (h2 : Continuous p'.2.full ∧ Continuous p'.2.driver ∧ Continuous p'.2.force) :
    p.1 = p'.1 ∧ ∀ d, S07.cutReadout 2 (d, p.2) = S07.cutReadout 2 (d, p'.2) := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  obtain ⟨e3, e4⟩ := Prod.mk.inj e3
  obtain ⟨e4, e5⟩ := Prod.mk.inj e4
  exact ⟨e1, fun d => readout_core d (dense_rat h1.1 h2.1 (congrFun e2))
    (dense_rat h1.2.1 h2.2.1 (congrFun e3)) (dense_rat h1.2.2 h2.2.2 (congrFun e4)) e5⟩

def Cont (g : Geometry) : Prop := Continuous g.full ∧ Continuous g.driver ∧ Continuous g.force

theorem measurableSet_cont : MeasurableSet {p : S07.CutSample | Cont p.2} := by
  have hg : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  have h1 : MeasurableSet {g : Geometry | Continuous g.full} := by
    have := hg.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)
    convert this using 1
    ext g; simp
  exact measurable_snd (h1.inter (P106.measurableSet_driver.inter P106.measurableSet_force))

/-- **A measurable core.** -/
theorem exists_core {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → S07.CutSample} (hX : Measurable X)
    {R : S07.CutSample → Prop} (h : ∀ᵐ ω ∂μ, Cont (X ω).2 ∧ R (X ω)) :
    ∃ G : Set S07.CutSample, MeasurableSet G ∧ (∀ᵐ ω ∂μ, X ω ∈ G) ∧
      ∀ p ∈ G, ∃ p', R p' ∧ p.1 = p'.1 ∧
        ∀ d, S07.cutReadout 2 (d, p.2) = S07.cutReadout 2 (d, p'.2) := by
  have hc : Measurable fun ω => code (X ω) := measurable_code.comp hX
  have h1 := Lib.N78_Mye.ae_map_of_ae μ _ hc (fun y => ∃ p, code p = y ∧ Cont p.2 ∧ R p)
    (h.mono fun ω hω => ⟨_, rfl, hω⟩)
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  refine ⟨code ⁻¹' Nᶜ ∩ {p | Cont p.2}, (measurable_code hNm.compl).inter measurableSet_cont,
    ?_, ?_⟩
  · filter_upwards [h, ae_of_ae_map hc.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0)] with ω a b
    exact ⟨b, a.1⟩
  · rintro p ⟨h2, h3⟩
    have h4 : ∃ p', code p' = code p ∧ Cont p'.2 ∧ R p' := by
      by_contra hn; exact h2 (hN hn)
    obtain ⟨p', e, hc', hR⟩ := h4
    obtain ⟨e1, e2⟩ := readout_of_code e.symm h3 hc'
    exact ⟨p', hR, e1, e2⟩

end CriticalFK.P229
