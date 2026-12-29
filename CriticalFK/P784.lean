import CriticalFK.P623Plan
import CriticalFK.P618Pole
import CriticalFK.P192Intrinsic
import CriticalFK.P495Central
import CriticalFK.S01StatementsLocalLaws

/-! P784: each side of a counted loop of the critical sphere has area strictly between zero and one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace CriticalFK.P784

/-- Critical areas charge every nonempty open set. -/
theorem full_support (h : CriticalFK.S01.P2_9) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
    ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < (s.2 : Measure ST2.Sphere) U := by
  filter_upwards [h.2.1.equals_nu, h.2.1.full_support] with s he hs
  rwa [he] at hs

/-- An almost sure property of the state survives counting the marked loops. -/
theorem decorated_of_state {P : Measure ST2.State} {ν : Measure ST3.LoopCollection}
    [SFinite P] [SFinite ν] {q : ST2.State → Prop} (h : ∀ᵐ s ∂P, q s) :
    ∀ᵐ r ∂S08.decoratedLoopPalm P ν, q r.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ r ∂S08.decoratedLoopPalm P ν, r.1 ∉ N := by
    have hm : MeasurableSet (Prod.fst ⁻¹' N : Set S08.DecoratedPalmPoint) := measurable_fst hNm
    rw [ae_iff]
    simp only [not_not]
    change S08.decoratedLoopPalm P ν (Prod.fst ⁻¹' N) = 0
    rw [← lintegral_indicator_one hm,
      P170.decorated_lintegral P ν (measurable_one.indicator hm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with s hs
    simp [indicator, hs]
  filter_upwards [h1] with r hr
  by_contra hc
  exact hr (hN hc)

/-- The two sides of a loop are disjoint. -/
theorem sides_disjoint (η : ST3.Loop) (s : Bool) :
    Disjoint (S08.sideDomain η s) (S08.sideDomain η (!s)) := by
  have key : Disjoint (S08.sideDomain η false) (S08.sideDomain η true) :=
    disjoint_left.2 fun _ h0 h1 => h0 (Or.inr h1)
  cases s
  · exact key
  · exact key.symm

/-- For a measure of full support, both sides of a Jordan loop have area in `(0, 1)`. -/
theorem side_bounds {s : ST2.State}
    (hs : ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty → 0 < (s.2 : Measure ST2.Sphere) U)
    {η : ST3.Loop} (hj : P192.Jordan η) (b : Bool) :
    0 < S08.sideArea (s, η, b) ∧ S08.sideArea (s, η, b) < 1 := by
  have hp := fun c => hs _ (P192.side_isOpen hj c) (P192.side_nonempty hj c)
  have hsum : (s.2 : Measure ST2.Sphere) (S08.sideDomain η b) +
      (s.2 : Measure ST2.Sphere) (S08.sideDomain η (!b)) ≤ 1 := by
    rw [← measure_union (sides_disjoint η b) (P192.side_isOpen hj (!b)).measurableSet]
    exact prob_le_one
  have hlt : (s.2 : Measure ST2.Sphere) (S08.sideDomain η b) < 1 :=
    (ENNReal.lt_add_right (measure_ne_top _ _) (hp (!b)).ne').trans_le hsum
  refine ⟨ENNReal.toReal_pos (hp b).ne' (measure_ne_top _ _), ?_⟩
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt

/-- **Positivity before tilting.** -/
theorem Gap5_of (h : CriticalFK.S01.P2_9) (hW : CriticalFK.S43.WholePlane)
    (hM : CriticalFK.S43.WholePlaneMobius) (hN : CriticalFK.S49.LoopNames) :
    CriticalFK.P623.Gap5 := by
  have hl : ∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection),
      ∀ i : ST3.Occurrence Γ, P192.Jordan (ST3.occurrenceLoop i) := by
    have he : S49.whole = (ST3.cle4Law : Measure ST3.LoopCollection) :=
      congrArg (fun Q : ProbabilityMeasure ST3.LoopCollection => (Q : Measure ST3.LoopCollection))
        hN.2.2.2
    rw [← he]
    filter_upwards [P618.whole_simple hW hM hN, P618.no_pole hW hM hN] with Γ hs hp i
    exact ⟨hs.1 i, hp i⟩
  have h1 : ∀ᵐ x ∂S08.criticalDecoratedPalm, ∀ i : ST3.Occurrence x.2.1,
      P192.Jordan (ST3.occurrenceLoop i) := P495.decorated_of_loops hl
  have h2 : ∀ᵐ x ∂S08.criticalDecoratedPalm, ∀ U : Set ST2.Sphere, IsOpen U → U.Nonempty →
      0 < (x.1.2 : Measure ST2.Sphere) U := decorated_of_state (full_support h)
  have h3 : ∀ᵐ x ∂S08.criticalDecoratedPalm, ∃ i : ST3.Occurrence x.2.1,
      ST3.occurrenceLoop i = x.2.2.1 := P495.palm_is_loop
  filter_upwards [h1, h2, h3] with x hx hs ⟨i, hi⟩
  exact side_bounds hs (hi ▸ hx i) x.2.2.2

end CriticalFK.P784
