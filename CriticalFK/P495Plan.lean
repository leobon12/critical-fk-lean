import CriticalFK.P495PlanLift

/-! Independent remaining pieces of E4. Interfaces are in P495PlanDefs. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

/-- Resampling source marks preserves each finite side-window law, including zero windows.
Use `remark_measurable`, `markMeasure_product`
(P495Remark.lean), `P191.measurable_of_code` (P191MarkedBundle.lean), and Mathlib's
`Measure.bind_apply` and `lintegral_map` (MeasureTheory/Measure/GiryMonad.lean). -/
def Gap1 : Prop := FiniteResamplingFacts

/-- Add the three independent area marks to the record-window marginal. The side=true
case flips the Palm fair bit, whose distribution is invariant. Use global `PlanRecordLaw.good` to identify the window on both sides. -/
def Gap2 : Prop := SphereResamplingFacts

/-- Choose the first successful round placement from a countable family at each
discrete finite core, using corner marks as its anchor. Transport the choice to all
marks over that core. Use `round_candidate_family` (P495RoundFamily.lean),
`roundFullTest_measurable` (P495RoundTests.lean), `countable_measurable_choice`
(P495CountableChoice.lean), and `P191.measurable_of_code`. Empty families return none.
Countable measurable unions are in Mathlib/MeasureTheory/MeasurableSpace/Basic.lean. -/
def Gap3 : Prop := SelectorFacts

/-- For a supplied selector, construct the conditional coupling of three marks.
Its countable measurable fibers make the selected colored readouts jointly measurable.
Apply `triple_observations_kernel` (P495TripleObservation.lean), with the product of
three area kernels; use `roundColored_measurable`, `recordColoredTarget_measurable`
(P495RoundReadouts.lean), `markMeasure_product` and `P49.threeAreaMarks_eq_pi`.
Mathlib Kernel.prod/map supplies the triple kernel. This does not construct the selector. -/
def Gap4 : Prop := CoreKernelFacts

/-- Recover the geometric conclusion and the Borel numerical tests deterministically.
Finish the existing draft `roundFullTest_witness` (P495RoundRecover.lean), then use
`Seamed.remark` (P495Remark.lean) and `Seamed.with_marks` (P495SideAssembly.lean).
The numerical clauses follow from `numbers_along` (P495Numbers.lean), or the perimeter
and filling-area limits in P495PairLimits.lean. Measurability uses P191.measurable_of_code
and Mathlib measurableSet_lt. No kernel selection is involved. -/
def Gap5 : Prop := RecoveryFacts

/-- Assemble supplied mark kernels over the COUNTABLE finite cores, then integrate
against each coordinate-record law of R. Source resampling and record resampling give
the marginals. `record_borel_lengths` (P495AllLengths.lean), `seamed_along`
(P495Seamed.lean), and the supplied numerical facts make the Borel failure sets tend
to zero; use Mathlib dominated convergence on indicators. Take delta=min(epsilon/100,1/6).
Integrate the 12*delta bound with Measure.compProd_apply; use the supplied push bound
for SidesNear, never assume it measurable. The six input interfaces are abstract,
so this assembly can be proved without any other gap proof. -/
def Gap6 : Prop :=
  FiniteResamplingFacts → SphereResamplingFacts → SelectorFacts → CoreKernelFacts →
    RecoveryFacts → PushBoundFacts →
    CriticalFK.S48.CollarTransfer → CriticalFK.S48.BoundaryOrientation →
    ∀ (a b : ℝ), 0 < a → a < b → ∀ (side : Bool) (n : ℕ → ℕ), StrictMono n →
      ∀ (J : Measure CutRecord), PlanRecordLaw J →
        ∀ (R : Measure PlanCutSpace), PlanCutInput a b side n J R →
          PlanSideCouplings a b side n

/-- Mix two couplings having the same second marginal, using the actual masses of
the two restrictions as weights. This needs no equality of the side masses. The
coupling premises ensure both normalized restrictions are probabilities, so neither
mass vanishes; finiteness excludes infinity. Use Mathlib Measure.restrict_add_restrict_compl,
Measure.map_add, Measure.map_smul and Measure.add_apply; normalization is in S09DefsCouplings.lean.
The bad set need not be measurable: outer measure is subadditive. -/
def Gap7 : Prop :=
  ∀ (E F : Type) [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]
    (μ : Measure E), IsFiniteMeasure μ → ∀ (ν : Measure F) (A : Set E), MeasurableSet A →
    ∀ (ε : ℝ) (p : E → F → Prop),
      P191.CoupledUpTo ε (normalizedFinite (μ.restrict A)) ν p →
      P191.CoupledUpTo ε (normalizedFinite (μ.restrict Aᶜ)) ν p →
        P191.CoupledUpTo ε (normalizedFinite μ) ν p

/-- Quantitative pushforward for an arbitrary predicate with a measurable bad set.
Restrict to B-complement and apply `P192.ae_map_push` (P192Push.lean). Decompose the
finite measure into its restrictions to B and its complement; the good part gives
zero outer mass to the failure predicate and the other part has total mass mu B.
Use Mathlib restrict_add_restrict_compl/map_add and monotonicity. -/
def Gap8 : Prop := PushBoundFacts

theorem SidesAlong_plan
    (h1 : CriticalFK.P495.Gap1) (h2 : CriticalFK.P495.Gap2)
    (h3 : CriticalFK.P495.Gap3) (h4 : CriticalFK.P495.Gap4)
    (h5 : CriticalFK.P495.Gap5) (h6 : CriticalFK.P495.Gap6)
    (h7 : CriticalFK.P495.Gap7) (h8 : CriticalFK.P495.Gap8)
    (hpair : CriticalFK.S48.ExactPairs) (hC : CriticalFK.S48.CollarTransfer)
    (hO : CriticalFK.S48.BoundaryOrientation) (hlength : CriticalFK.S48.LengthAgreement)
    (hcut : CriticalFK.S08.P5_9) (hSphere : CriticalFK.S02.CLE4SphereLaw)
    (hRing : CriticalFK.S03.U3_ring) : CriticalFK.S48.SidesAlong := by
  intro a b ha hab _ _ r hr
  obtain ⟨J₀, hJ₀, s₀, hs₀, R₀, hR₀⟩ :=
    plan_cut_input hpair hcut hlength hSphere hRing ha hab false hr
  have hc₀ := h6 h1 h2 h3 h4 h5 h8 hC hO a b ha hab false
    (r ∘ s₀) (hr.comp hs₀) J₀ hJ₀ R₀ hR₀
  obtain ⟨J₁, hJ₁, s₁, hs₁, R₁, hR₁⟩ :=
    plan_cut_input hpair hcut hlength hSphere hRing ha hab true (hr.comp hs₀)
  have hc₁ := h6 h1 h2 h3 h4 h5 h8 hC hO a b ha hab true
    ((r ∘ s₀) ∘ s₁) ((hr.comp hs₀).comp hs₁) J₁ hJ₁ R₁ hR₁
  have hc : ∀ ε > 0, ∀ᶠ j in atTop,
      P191.CoupledUpTo ε
        (normalizedFinite (finiteWindowLaw a b (r (s₀ (s₁ j)))))
        (normalizedFinite (sphereWindowLaw a b)) (P191.SidesNear ε) := by
    intro ε hε
    filter_upwards [hs₁.tendsto_atTop.eventually (hc₀ ε hε), hc₁ ε hε]
      with j hj₀ hj₁
    have hA : MeasurableSet {x : FiniteMarked | x.2.2 = false} :=
      measurable_finiteSide (measurableSet_singleton false)
    have he : ({x : FiniteMarked | x.2.2 = false} : Set FiniteMarked)ᶜ =
        {x : FiniteMarked | x.2.2 = true} := by
      ext x
      cases x.2.2 <;> simp
    apply h7 FiniteMarked SphereMarked (finiteWindowLaw a b (r (s₀ (s₁ j))))
      inferInstance (normalizedFinite (sphereWindowLaw a b)) _ hA ε (P191.SidesNear ε) hj₀
    simpa only [he, finiteSideWindow, Function.comp_apply] using hj₁
  obtain ⟨t, ht, Q, hQ, hleft, hright, N, _, hN, hnear⟩ :=
    P191.couple_sequence (fun _ _ _ _ h h' => h'.mono h) hc
      (r := id) (fun _ _ h => h)
  refine ⟨s₀ ∘ s₁ ∘ t, hs₀.comp (hs₁.comp ht), Q, hQ, hleft, hright, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
  exact hnear x hx

#print axioms SidesAlong_plan
end CriticalFK.P495
