import CriticalFK.P357Sub
import CriticalFK.P53LocalClass
import CriticalFK.P202Lift

/-! The readers on a locally absolutely continuous law, and the general reader from an injective code. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356 S01

/-- A good chaos from which the field is read. -/
def Ok (V : Window) (g : Fld V) : Prop :=
  GoodChaos V (criticalChaos g) ∧ Rec rad V (criticalChaos g) g

theorem good_restrict {U V : Window} (hVU : V ≤ U) {μ : Measure ℂ} (h : GoodChaos U μ) :
    GoodChaos V (μ.restrict (points V)) := by
  have hm : MeasurableSet (points V) := V.isOpen.measurableSet
  refine ⟨⟨?_, fun K hK hKV => (Measure.restrict_apply_le _ _).trans_lt (h.1.2 K hK (hKV.trans hVU))⟩,
    fun z => le_antisymm ((Measure.restrict_apply_le _ _).trans (h.2.1 z).le) bot_le,
    fun W hW hWV hn => ?_⟩
  · rw [Measure.restrict_apply hm.compl, compl_inter_self, measure_empty]
  · rw [Measure.restrict_apply hW.measurableSet, inter_eq_left.2 hWV]
    exact h.2.2 W hW (hWV.trans hVU) hn

theorem good_smul {V : Window} {μ : Measure ℂ} (h : GoodChaos V μ) (c : ℝ) :
    GoodChaos V (ENNReal.ofReal (Real.exp (2 * c)) • μ) := by
  refine ⟨⟨?_, fun K hK hKV => ?_⟩, fun z => ?_, fun W hW hWV hn => ?_⟩
  · rw [Measure.smul_apply, h.1.1, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.1.2 K hK hKV)
  · rw [Measure.smul_apply, h.2.1, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (h.2.2 W hW hWV hn).ne'

theorem Ok.shift {V : Window} {g : Fld V} (h : Ok V g) (c : ℝ) : Ok V (shift g c) := by
  rw [Ok, P53.criticalChaos_shift]
  exact ⟨good_smul h.1 c, h.2.shift rad_pos rad_lim h.1 c⟩

theorem plane_ok (V : Window) : ∀ᵐ h : PlaneField ∂Q, Ok V (restrictField V h) := by
  have hL := L2_2_proved ⊤ Q Q_prob P52.wholePlane_localAC
  filter_upwards [hL.1.2.1, (hL.2.1 V le_top).2, plane_rec] with h a b c
  rw [Ok, b]
  exact ⟨good_restrict le_top a, c.restrict rad_pos rad_lim le_top⟩

/-- **On a locally absolutely continuous law the fields are read on every chart.** -/
theorem local_ok {U : Window} {P : Measure (Fld U)} {V : Window} {ρ : Test V} (hP : PinnedAC P V ρ)
    (hm : Measurable fun h : Fld U => pin ρ (restrictField V h)) :
    ∀ᵐ g ∂P, Ok V (restrictField V g) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn _
  have h1 : ∀ᵐ h : PlaneField ∂Q, Ok V (pin ρ (restrictField V h)) :=
    (plane_ok V).mono fun h hh => hh.shift _
  have h2 : ∀ᵐ g ∂pinnedReference V ρ, Ok V g :=
    P202.ae_map_of ((P53.measurable_pin ρ).comp (Lib.N2_3R.measurable_restrictField le_top)) h1
  refine (ae_of_ae_map hm.aemeasurable (hP.2.2 h2)).mono fun g hg => ?_
  have := hg.shift (restrictField V g ρ)
  rwa [P53.shift_pin] at this

/-- **A reader from a code which separates almost every point.** -/
theorem reader_of_code {Ω O C : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace O] [MeasurableSpace C] [MeasurableSpace.CountablySeparated C] {P : Measure Ω}
    {o : Ω → O} (ho : Measurable o) {c : O → C} (hc : Measurable c) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (hi : ∀ ω ∈ G, ∀ ω' ∈ G, c (o ω) = c (o ω') → ω = ω') : S16.HasReader P o id := by
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hG)
  have hS : ∀ ω : ↥Tᶜ, ω.1 ∈ G := fun ω => by_contra fun h => ω.2 (hT h)
  have : StandardBorelSpace ↥Tᶜ := hTm.compl.standardBorel
  have he : MeasurableEmbedding fun ω : ↥Tᶜ => c (o ω.1) :=
    (hc.comp (ho.comp measurable_subtype_coe)).measurableEmbedding fun ω ω' h =>
      Subtype.ext (hi _ (hS ω) _ (hS ω') h)
  obtain ⟨r, hr, hrc⟩ := he.exists_measurable_extend measurable_subtype_coe fun _ => inferInstance
  refine ⟨r ∘ c, hr.comp hc, ?_⟩
  have hn : ∀ᵐ ω ∂P, ω ∉ T := measure_eq_zero_iff_ae_notMem.1 hT0
  filter_upwards [hn] with ω hω
  exact congrFun hrc ⟨ω, hω⟩

/-- The code of a measure on a countable family of windows. -/
def code (V : ℕ → Window) (μ : Measure ℂ) : ℕ × ℕ × ℕ → ℝ := fun i =>
  S16.testedLogBallReader (μ.restrict (points (V i.1))) m0 (rad i.2.1) (fam i.2.2)

theorem measurable_restr {s : Set ℂ} (hs : MeasurableSet s) :
    Measurable fun μ : Measure ℂ => μ.restrict s := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp only [Measure.restrict_apply ht]
  exact Measure.measurable_coe (ht.inter hs)

theorem measurable_code (V : ℕ → Window) : Measurable (code V) :=
  measurable_pi_iff.2 fun i => (measurable_tested m0 _ (fam i.2.2).contDiff.continuous).comp
    (measurable_restr (V i.1).isOpen.measurableSet)

end CriticalFK.P357
