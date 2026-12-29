import CriticalFK.S01DefsLocal
import CriticalFK.S01DefsCylinder
import CriticalFK.S01DefsEstimates
import CriticalFK.S01DefsDisintegration
import CriticalFK.S01DefsPullback
import CriticalFK.S01DefsSampling
import CriticalFK.S01DefsLocalLaws
import CriticalFK.S01StatementsLocal
import CriticalFK.S01StatementsTransfer
import CriticalFK.S01StatementsCylinder
import CriticalFK.S01StatementsSampling
import CriticalFK.S01StatementsLimit
import CriticalFK.S01StatementsLocalLaws
import CriticalFK.S01StatementsInterfaces
import CriticalFK.S01DefinitionChecks

/-! S01 assembly. Only logic is proved here; the analytic statements remain
named propositions for their assigned provers. No ST2 statement theorem is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

theorem nearTwo_and {A B : ℝ → Prop} (hA : NearTwo A) (hB : NearTwo B) :
    NearTwo (fun γ => A γ ∧ B γ) := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  refine ⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, ?_⟩
  intro γ hγ
  exact ⟨hA γ ⟨lt_of_le_of_lt (le_max_left a b) hγ.1, hγ.2⟩,
    hB γ ⟨lt_of_le_of_lt (le_max_right a b) hγ.1, hγ.2⟩⟩

/-- Printed Lemma 2.2, including display (2.2). -/
theorem L2_2_of (h : L2_2) (hc : E2_2) :
    ∀ (U : Window) (P : Measure (Fld U)), IsProbabilityMeasure P → LocalAC U P →
      CriticalLimits U P ∧
      (∀ F : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F (points U) →
        LocalAC U (P.map (fun h => h + regular U F))) ∧
      ∀ (V : Window) (f : ℂ → ℂ), MoT.ConfOnto f V U →
        LocalAC V (P.map (MoT.chg 2 V f)) ∧
        ∀ᵐ h ∂P, (criticalChaos (MoT.chg 2 V f h)).map f = criticalChaos h := by
  intro U P hP hloc
  obtain ⟨hlim, -, hsmooth, hconf⟩ := h U P hP hloc
  exact ⟨hlim, hsmooth, fun V f hf => ⟨(hconf V f hf).2, hc U V P hP hloc f hf⟩⟩

/-- Printed Lemma 2.3: its joint representation is the L2_3 obligation;
E2_3 also fixes the Radon–Nikodym density and area normalization. -/
theorem L2_3_of (h : L2_3) (hd : E2_3) : L2_3 ∧ E2_3 := ⟨h, hd⟩

/-- Printed Lemma 2.4 is one indivisible uniform-moment obligation. -/
theorem L2_4_of (h : L2_4) :
    ∃ γ₀ ∈ Ioo (Real.sqrt 2) 2, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ γ ∈ Ioo γ₀ 2,
        Moment (diskLaw 0 1) s (fun h => normalizedChaos γ h (Metric.ball 0 (1 / 2))) ≤
          ENNReal.ofReal C ∧
        ∀ k : ℤ, Moment shapeLaw s (fun ω =>
          cylinderChaos γ (lateralField ω) (cylinderSlab k (k + 1))) ≤ ENNReal.ofReal C := h

/-- Printed Lemma 2.5 and its normalized field/area formula (2.5). -/
theorem L2_5_of (h : L2_5) (hn : E2_5) : L2_5 ∧ E2_5 := ⟨h, hn⟩

/-- Printed Proposition 2.6: the unique prescribed limit and fresh-triple invariance. -/
theorem P2_6_of (h : P2_6) :
    cylinderLimitLaw = (ST2.Pcrit : Measure ST2.State) ∧
    ST2.ConvergesInLaw ST2.subcriticalLaw ST2.Pcrit ∧
    (∀ L : ST2.Law, ST2.ConvergesInLaw ST2.subcriticalLaw L → L = ST2.Pcrit) ∧
    ST2.ResamplingInvariant ST2.Pcrit := by
  obtain ⟨-, -, -, -, hid, hc, hu, hr⟩ := h
  exact ⟨hid, hc, hu, hr⟩

/-- Printed Lemma 2.7: the critical translated law, with the random shift retained. -/
theorem L2_7_of (h : L2_7) :
    ∀ q : ℝ → ℝ, SmoothTranslationDensity q →
      FiniteSlabAC (translatedFieldLaw shapeLaw criticalCylinderField q) := by
  intro q hq
  exact (h.1 q hq).2.2

/-- Repaired printed Lemma 2.8; the more detailed obligation also includes subcritical laws. -/
theorem L2_8_of (h : L2_8) :
    ∀ q : ℝ → ℝ, SmoothTranslationDensity q → ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
      ∀ (U : Fin k → Set ℂ) (D : Fin k → Window) (V : Fin m → Window)
        (ρ : ∀ j, Test (V j)), SeparatedPatches U D V → (∀ j, (∫ z : ℂ, ρ j z) = 1) →
        ((observationSampleLaw k m q V ρ).restrict {x | ∀ i, x.2 i ∈ U i}) ≪
          (observationReference V ρ).prod
            (Measure.pi (fun i => cylinderLebesgue.restrict (U i))) := by
  intro q hq k hk m U D V ρ hsep hρ
  exact (h.1 q hq k hk m U D V ρ hsep hρ).2.2

/-- Printed Proposition 2.9, with re-marking invariance supplied by its named step. -/
theorem P2_9_of (h : P2_9) (hr : U2_4_Resampling) :
    LocalAC sampledPlaneWindow sampledPlaneLaw ∧
    ST2.AreaRealization ST2.Pcrit ST2.criticalArea ∧
    ST2.Nondegenerate ST2.Pcrit ∧ ST2.ResamplingInvariant ST2.Pcrit := by
  exact ⟨h.1, h.2.1, h.2.2.2.1, hr⟩

/-- `ST2.Pcrit` is by definition a limit in law of the subcritical laws if there is one:
a limit which is unique is `ST2.Pcrit`. No metric input is needed. -/
theorem selected_limit_of_unique (L : ST2.Law)
    (hlim : ST2.ConvergesInLaw ST2.subcriticalLaw L)
    (huniq : ∀ L' : ST2.Law, ST2.ConvergesInLaw ST2.subcriticalLaw L' → L' = L) : ST2.Pcrit = L :=
  huniq _ (Classical.epsilon_spec (p := fun P => ST2.ConvergesInLaw ST2.subcriticalLaw P) ⟨L, hlim⟩)

/-- Theorem 1.1 without its metric part. Uses exactly ST2.subcriticalLaw,
ST2.Pcrit and ST2.criticalArea. The hypotheses are the two assigned analytic
propositions, not imported unproved ST2 theorems. -/
theorem T1_field_area_of (h6 : P2_6) (h9 : P2_9) : FieldAreaSphereLaw := by
  obtain ⟨hs, -, -, -, -, hc, hu, hr⟩ := h6
  exact ⟨hs, hc, hu, h9.2.2.2.1, h9.2.1, hr⟩

end CriticalFK.S01
