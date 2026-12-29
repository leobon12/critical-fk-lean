import CriticalFK.P2048Rule
import CriticalFK.P2046Final

/-! P2048: **`P1856.Gap4`**, the places on the ring of a large step: from one sample to charts, and the assembly. The hints are those of `P2046` for the disk inside. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2048
open I01 P1856 P2046 P2138

theorem ok_measurable (C : Case) (j e h : ℕ) :
    MeasurableSet {s | Ok e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2} := by
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have m := raw_measurable C j
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact ((mf j).comp measurable_fst) P1734.flag_measurable
  · exact m (measurableSet_setOfPred.2 (completeAt_measurable e _))
  · have h1 : {s | ∀ q ∈ ruleOf (fillAt (C.scene j s).data e) (ringAt (C.scene j s).data e) ((C.raw j s).2 e) ((Encodable.decode h).getD none),
        Holds (C.scene j s) q} = ⋂ q : Entry, {s | q ∈ ruleAt fillAt ringAt e h (C.raw j s)}ᶜ ∪ {s | Holds (C.scene j s) q} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
      rfl
    change MeasurableSet {s | ∀ q ∈ ruleOf (fillAt (C.scene j s).data e) (ringAt (C.scene j s).data e) ((C.raw j s).2 e) ((Encodable.decode h).getD none),
        Holds (C.scene j s) q}
    rw [h1]
    refine .iInter fun q => .union (.compl ?_) (holds_measurable C j q)
    exact (ruleAt_measurable fillAt ringAt e h).comp m (MeasurableSet.of_discrete (s := {l : List Entry | q ∈ l}))

/-- **From samples to charts.** -/
theorem secure_of (C : Case) (e n h bound : ℕ) {V : Set (C.Ω × MosaicMarks)} {A : Set MarkedReading} (hA : MeasurableSet A)
    (hη : ∀ (T : Table) (g : Guide), (Encodable.decode h).getD none = some (T,g) → ∀ s ∈ V, ∀ B ∈ ballsOf T, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1))
    (hV : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, markedReading C.x C.T s ∈ A ↔ s ∈ V)
    (ho : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ V → ∀ᶠ j in atTop,
      Ok e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2) (Z : Set ℂ) :
    C.Secure bound V fun j => {s | ¬ (C.scene j s).Located (1 / (n + 1)) Z (OnRing e (C.scene j s)) (ruleAt fillAt ringAt e h (C.raw j s))} := by
  intro ε hε
  have hS := case_stable C bound
  have hV' := (ae_allCharts C.x.primary C.c _).1 hV bound
  have ho' := (ae_allCharts C.x.primary C.c _).1 ho bound
  rcases V.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨∅, univ, .empty, isOpen_univ, by simp, by simp⟩
  refine ⟨A, univ, hA, isOpen_univ, ?_, ?_⟩
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hV'] with s hs h1
    exact h1.2 ⟨hs.2 h1.1, trivial⟩
  · have h2 := hS.vanish (C := fun j => {s | markedReading C.x C.T s ∈ A} ∩
        {s | Ok e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2}ᶜ)
      (fun j => (hS.read.nullMeasurableSet_preimage hA).inter (ok_measurable C j e h).compl.nullMeasurableSet)
      (by
        filter_upwards [hV', ho'] with s h1 h2
        by_cases hs : s ∈ V
        · filter_upwards [h2 hs] with j hj h3 using h3.2 hj
        · exact .of_forall fun j h3 => hs (h1.1 h3.1)) hε
    filter_upwards [h2] with j hj
    refine le_trans ?_ hj
    have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      exact P1115.event_measurable C.x.primary C.c bound j (mf j)
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE]
    refine measure_mono fun s hs => ⟨⟨hs.1.1.1, fun hok => hs.1.2 ?_⟩, hs.2⟩
    exact located_of (S := C.scene j s) ⟨⟨C.sep, hok.1⟩, hs.2.2⟩ (U := (C.raw j s).2) (fun T g ht B hB => hη T g ht s₀ hs₀ B hB) hok Z

/-- At almost every sample with a fitting hint the rule is right for large sizes. -/
theorem ok_ae (hB : Base) (C : Case) (e n : ℕ) (t : Hint) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Fits n t (Case.look C e s) →
    ∀ᶠ j in atTop, Ok e t (C.scene j s) (C.raw j s).2 := by
  rcases t with _ | ⟨h, g⟩
  · filter_upwards [fit_ae C, absent_ae hB C e] with s a1 a2 hs
    filter_upwards [a1, a2 hs] with j b1 b2 using one_none b1 b2
  · filter_upwards [fit_ae C, P2139.Gap2_of hB C e, P2140.Gap3_of hB C e h g, covered_ae hB C e h, right_ae hB C e h] with s a1 a2 a3 a4 a5 hs
    filter_upwards [a1, a2, a3 hs.1 hs.2.1, a4 hs.1, a5 hs.1] with j b1 b2 b3 b4 b5
    refine one_table (U := (C.raw j s).2) b1 rfl (fun B hB => ?_) fun d hd => ⟨b2 d hd, b3 d hd, b4 d hd, b5 d hd⟩
    obtain ⟨r, hr, hB⟩ := List.mem_flatMap.1 hB
    exact (hs.1.balls r hr).2 B hB

/-- **`P1856.Gap4`: the places on the ring of a large step.** -/
theorem Gap4_of : CriticalFK.P1856.Gap4 := by
  intro hB e
  have ml : Measurable (P2046.look e) := by
    refine ((measurable_pi_apply e).comp measurable_snd.fst.snd.fst).prodMk (((measurable_pi_apply e).comp measurable_snd.fst.snd.snd).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp measurable_snd.snd))
  refine ⟨fun n h => {σ | Fits n ((Encodable.decode h).getD none) (P2046.look e σ.1)}, fun _ h => ruleAt fillAt ringAt e h,
    fun n h => (ml.comp measurable_fst) (fits_measurable n _), fun _ h => ruleAt_measurable fillAt ringAt e h,
    fun r hr n h σ u => ?_, fun C Z _ => ⟨?_, fun n h bound => ?_⟩⟩
  · change Fits n _ (P2046.look e (convertSignature r σ)) ↔ Fits n _ (P2046.look e σ)
    rw [look_convert]; exact fits_conv hr n _ _
  · filter_upwards [ae_all_iff.2 (P2143.Gap6_of hB C e), ae_all_iff.2 (P2144.Gap7_of hB C e)] with s a1 a2 _ n
    by_cases h0 : (Case.look C e s).2.1 [] = .inl ()
    · refine ⟨Encodable.encode (none : Hint), ?_⟩
      rw [Encodable.encodek]; exact h0
    · obtain ⟨h, h1, h2⟩ := a1 n h0
      obtain ⟨g, h3⟩ := a2 h h1
      refine ⟨Encodable.encode (some (h,g) : Hint), ?_⟩
      rw [Encodable.encodek]; exact ⟨h1, h3, h2⟩
  · obtain ⟨R, mR, hRe⟩ := look_read hB C e
    refine (secure_of C e n h bound (V := {s | Fits n ((Encodable.decode h).getD none) (Case.look C e s)})
      (A := R ⁻¹' {v | Fits n ((Encodable.decode h).getD none) v}) (mR (fits_measurable n _)) ?_ ?_ (ok_ae hB C e n _) Z).mono (fun s hs => hs.2) fun j => subset_rfl
    · intro T g ht s hs B hB
      change Fits n _ _ at hs
      rw [ht] at hs
      obtain ⟨r, hr, hB⟩ := List.mem_flatMap.1 hB
      exact hs.2.2 r hr B hB
    · filter_upwards [hRe] with s hs
      change Fits n _ (R _) ↔ Fits n _ (P2046.look e (C.sight s).1)
      rw [hs]

end CriticalFK.P2048
#check (CriticalFK.P2048.Gap4_of : CriticalFK.P1856.Gap4)
#print axioms CriticalFK.P2048.Gap4_of
