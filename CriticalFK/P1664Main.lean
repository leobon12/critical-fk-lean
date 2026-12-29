import CriticalFK.P1664Disks
import CriticalFK.P506Selectors
import CriticalFK.P800Padding
import CriticalFK.P967Primary
import CriticalFK.K20Tapes
import CriticalFK.K24Law

/-! P1664: assembly. For fixed marks the disk of an actual block is the point with fresh numbers, or
one of finitely many named disks; then the marks are integrated over their finite box. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1664
open I01 S48 P967

/-- The point with numbers of its own. -/
theorem fallback_bound {P : ℝ} [IsProbabilityMeasure (pairLaw P)] (e n i : ℕ) {A : Set FanInput}
    (hA : MeasurableSet A) :
    pairLaw P {x | ((P480.ptF,fun k => augmentationSeed x.2.1.2
      [e,n,i,k.1.val,Encodable.encode k.2.1] k.2.2) : FanInput) ∈ A} ≤ fanLaw 0 A := by
  let f : SeedKey → SeedKey := fun k => (5,[e,n,i,k.1.val,Encodable.encode k.2.1],k.2.2)
  have hf : Function.Injective f := by
    rintro ⟨a, l, j⟩ ⟨a', l', j'⟩ h
    simp only [f, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Encodable.encode_inj] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Fin.ext h1, h2, h3]
  have hS : MeasurableSet {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A} := measurable_prodMk_left hA
  have key := P1302.fresh f hf P univ _ hS
  refine le_trans (measure_mono (t := {x | x ∈ univ ∧ (fun a => P562.palmTape x (f a)) ∈
    {v : Seeds | ((P480.ptF,v) : FanInput) ∈ A}}) fun x hx => ⟨mem_univ _, hx⟩) (key.trans ?_)
  refine (mul_le_of_le_one_left' prob_le_one).trans (le_of_eq ?_)
  rw [show fanLaw 0 = (P480.crit 0).prod seedsLaw from rfl, Measure.prod_apply hA,
    P800.crit_zero_eq, lintegral_dirac]
  rfl

/-- The event of the lemma for fixed marks. -/
def hits (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (P L : ℝ) (A : Set FanInput) :
    Set (PalmSample × MosaicMarks) :=
  {z | c.Realized z.1 P z.2 ∧ ((blockDiskAt (actualBlockAtom c b z.1 P z.2) i).1.1 : ℝ) ≤ L ∧
    ((blockDiskAt (actualBlockAtom c b z.1 P z.2) i).1,actualBlockSeeds c b z.1 P z.2 i) ∈ A}

theorem hits_measurable (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (P L : ℝ) {A : Set FanInput}
    (hA : MeasurableSet A) : MeasurableSet (hits c b i P L A) := by
  obtain ⟨h1, -, h2, -⟩ := P963.Gap2_of c P
  have h3 : Measurable fun z : PalmSample × MosaicMarks =>
      (blockDiskAt (actualBlockAtom c b z.1 P z.2) i).1 :=
    (measurable_of_countable fun a : BlockAtom c b => (blockDiskAt a i).1).comp (h2 b).1
  have h4 : Measurable fun z : PalmSample × MosaicMarks => actualBlockSeeds c b z.1 P z.2 i :=
    (measurable_pi_apply i).comp (h2 b).2
  refine (measurableSet_setOfPred.2 h1).inter (MeasurableSet.inter ?_ ((h3.prodMk h4) hA))
  exact h3 (MeasurableSet.of_discrete (s := {D : S13.TaggedDisk | (D.1:ℝ) ≤ L}))

theorem hits_cover (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (P L : ℝ) (A : Set FanInput)
    (m : MosaicMarks) : {x | (x,m) ∈ hits c b i P L A ∧ x.2.2.2 = false} ⊆
      {x | ((P480.ptF,fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2) : FanInput) ∈ A} ∪
      {x | 0 < palmBlue x ∧ ((P480.ptF,K24.shownTape (Encodable.encode c) b.val i x) : FanInput) ∈ A} ∪
      ⋃ κ : Name c.key.requests i, {x | ∃ D, named P c.key.requests m κ x = some D ∧
        0 < D.filling.1 ∧ (D.filling.1 : ℝ) ≤ L ∧ ∀ J, joinedDisk D.filling.2 = some J →
          ((D.filling,localizedDiskSeeds x.2.1 D J) : FanInput) ∈ A} := by
  rintro x ⟨⟨hr, hL, hAx⟩, hbit⟩
  have hd := decode (b := b) hr i
  dsimp only at hL hAx
  cases h : actualBlockDisk c b x P m i with
  | none =>
    simp only [h] at hd
    rw [hd] at hAx
    have e0 : P2243.plainSeeds c b x P m i = fun k => augmentationSeed x.2.1.2
        [Encodable.encode c,b.val,i,k.1.val,Encodable.encode k.2.1] k.2.2 := by
      unfold P2243.plainSeeds; rw [h]
    change ((P480.ptF,P2243.shownSeeds c b x P m i) : FanInput) ∈ A at hAx
    cases hs : P2243.headSlot c b with
    | none =>
      rw [P2243.shown_none hs, e0] at hAx
      exact Or.inl (Or.inl hAx)
    | some n =>
      obtain ⟨hrun, hblue⟩ := K24.run_eq hbit hr hs
      by_cases hi : i = (blockDisks (actualBlockAtom c b x P m)).length
      · refine Or.inl (Or.inr ⟨hblue, ?_⟩)
        have e : P2243.shownSeeds c b x P m i = K24.shownTape (Encodable.encode c) b.val i x := by
          funext k
          rw [P2243.shown_some hs, hrun, e0]
          simp only [hi, true_and, K24.shownTape]
        rwa [e] at hAx
      · have e : P2243.shownSeeds c b x P m i = P2243.plainSeeds c b x P m i := by
          funext k
          rw [P2243.shown_some hs, ite_eq_right fun hc => hi hc.1]
        rw [e, e0] at hAx
        exact Or.inl (Or.inl hAx)
  | some D =>
    rw [K20.seeds_plain h] at hAx
    unfold P2243.plainSeeds at hAx
    simp only [h] at hd hAx
    obtain ⟨hD, κ, hκ⟩ := hd
    rw [hD] at hAx hL
    rcases Nat.eq_zero_or_pos D.filling.1 with h0 | h0
    · refine Or.inl (Or.inl ?_)
      have h1 : D.filling = P480.ptF := by
        obtain ⟨⟨n, E⟩, f, a, u⟩ := D
        dsimp only at h0 ⊢
        subst h0
        exact congrArg (Sigma.mk 0) (P71.disk_zero E)
      have h2 : joinedDisk D.filling.2 = none := by rw [h1]; exact P506.joinedDisk_zero _
      rw [h2] at hAx
      dsimp only at hAx
      rw [h1] at hAx
      exact hAx
    · refine Or.inr (mem_iUnion.2 ⟨κ, D, hκ, h0, hL, fun J hJ => ?_⟩)
      rw [hJ] at hAx
      exact hAx

theorem marks_bound (h1 : PairSpots) (h2 : SpotBlind) (c : FiniteChartCode) (b : Fin c.blocks)
    (i : ℕ) {P L : ℝ} (hP : 0 < P) [IsProbabilityMeasure (pairLaw P)] {A : Set FanInput}
    (hA : MeasurableSet A) {t : ℝ≥0∞} (ht : ∀ n : ℕ, (n:ℝ) ≤ L → fanLaw n A ≤ t) (m : MosaicMarks) :
    pairLaw P {x | (x,m) ∈ hits c b i P L A} ≤
      (2 + Fintype.card (Name c.key.requests i)) * t := by
  by_cases hL : 0 ≤ L
  · have h0 := ht 0 (by simpa using hL)
    refine (measure_mono_ae (t := _) ((K24.bit_ae P).mono fun x hx h => hits_cover c b i P L A m ⟨h, hx⟩)).trans ((measure_union_le _ _).trans ?_)
    rw [add_mul, two_mul]
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ((fallback_bound _ _ _ hA).trans h0) ((K24.shown_fallback _ _ _ hA).trans h0))) ?_
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ t fun κ _ => ?_).trans (le_of_eq ?_)
    · exact spot_bound h1 h2 hP _ _ _ (fun _ => name_legal P c.key.requests m κ)
        (fun n => (n:ℝ) ≤ L) hA ht
    · rw [nsmul_eq_mul, Finset.card_univ]
  · have : {x | (x,m) ∈ hits c b i P L A} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hL (le_trans (Nat.cast_nonneg _) hx.2.1)
    rw [this, measure_empty]
    exact zero_le

/-- **The lemma from the two facts on named disks.** -/
theorem disks_of (h1 : PairSpots) (h2 : SpotBlind) : P967.PayloadDisks := by
  intro Ω _ p hp c bound b i K η _
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hlaw : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  let R : Set MosaicMarks := univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound
  have hR : mosaicMarkLaw R < ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr
      (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
    simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (Set.to_countable _).measurableSet
  refine ⟨(2 + Fintype.card (Name c.key.requests i)) * mosaicMarkLaw R,
    ENNReal.mul_ne_top (by finiteness) hR.ne, Eventually.of_forall fun j A hA t ht => ?_⟩
  obtain ⟨hP, hf, hmap⟩ := hp.1.2.1 j
  have hprob : IsProbabilityMeasure (pairLaw (p.scale j)) := by
    exact ⟨by rw [← hmap, Measure.map_apply hf MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  let G : Set (PalmSample × MosaicMarks) := hits c b i (p.scale j) (K * p.scale j) A ∩ univ ×ˢ R
  have hG : MeasurableSet G := (hits_measurable c b i _ _ hA).inter (MeasurableSet.univ.prod hRm)
  have hg : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have hE : MeasurableSet (finiteChartEvent p c bound j) := P1115.event_measurable p c bound j hf
  unfold finiteChartMeasure
  rw [Measure.restrict_apply' hE]
  refine (measure_mono (t := (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) ⁻¹' G)
    fun z hz => ?_).trans ?_
  · exact ⟨⟨hz.2.2, hz.1.1, hz.1.2⟩, mem_univ _, mem_univ _, hz.2.1.1.1, hz.2.1.2⟩
  rw [Measure.prod_apply_symm (hg hG)]
  calc _ ≤ ∫⁻ m, R.indicator (fun _ => (2 + Fintype.card (Name c.key.requests i)) * t) m
          ∂mosaicMarkLaw := by
        refine lintegral_mono fun m => ?_
        by_cases hm : m ∈ R
        · rw [indicator_of_mem hm]
          refine le_trans ?_ (marks_bound h1 h2 c b i hP hA ht m)
          rw [← hmap]
          refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply hf.aemeasurable _)
          exact hω.1
        · rw [indicator_of_notMem hm]
          refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => hm hω.2.2) measure_empty)
    _ = (2 + Fintype.card (Name c.key.requests i)) * t * mosaicMarkLaw R := by
        rw [lintegral_indicator hRm, setLIntegral_const]
    _ ≤ _ := by
        rw [mul_right_comm]
        exact le_add_self

end CriticalFK.P1664
