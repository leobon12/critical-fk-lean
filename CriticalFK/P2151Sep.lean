import CriticalFK.P1629Final
import CriticalFK.P2067Charts
import CriticalFK.P553First

/-! P2151, part (c): a normal code with ONE block, stable and with free slots, is `Separable`. The blocks are arbitrary, no buffers: `P1797.Gap14_of` and `P1629.absorbs_null` are
repeated with "stable" for "supported" (their proofs use nothing else). -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P2151
open I01

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

section
open P965 P1514 P1684
open P1683 (reqs clean_ev)

/-- All transport and threshold rows count their slots (`P1797.Gap14_of` without buffers). -/
theorem links_counted (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode) (bound : ℕ) :
    ∃ F : Finset (P881.Expr c), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound → ∀ᶠ j in atTop, P1629.RowsFull c (p.finite j z.1) (p.scale j) z.2 F P1629.IsLinkRow := by
  have pp := hp.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hk := extraction_of hp
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have h1 := typical_ae hT hF hk hp.limits
  have h2 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  refine ⟨box1 _ _ (rowd c), ?_⟩
  filter_upwards [h2, P1160.quiet_ae mt (h1.mono fun ω h => h.2), P1338.good_ae hT hF hk hp.limits c.key.requests] with z a1 a2 a3 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := spread_of (a3 (hR.mono fun j hj => hj.1))
  have W : ∀ᶠ j in atTop, ∀ i < (reqs c).length, ∀ k < 2, ∀ i' < (reqs c).length, ∀ k' < 2,
      Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (lots c) i k i' k'
  filter_upwards [hR, sit_ev H, clean_ev H, W] with j k1 k2 k3 k4
  exact CriticalFK.P1797.rows_of k1 (nice_of k1 k2 k3) fun i k i' k' h1 h2 h3 h4 => k4 i h1 k h2 i' h3 k' h4

end

section
open P1629
/-- **A compilable code without `Absorbs` is stable with free slots on a null set only** (`P1629.absorbs_null` without buffers). -/
theorem absorbs_null (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (G : MacroPieces) (h : RingSpread)
    (hp : P1630.Extr p) (c : FiniteChartCode) (hc : c.Compilable) (bound : ℕ) (hn : ¬ c.Absorbs) : (p.law.prod mosaicMarkLaw) {z | z ∈ stableChartEvent p c bound ∧
      ∀ᶠ j in atTop, P1629.Free c (p.finite j z.1) (p.scale j) z.2} = 0 := by
  obtain ⟨F1, q1⟩ := terminals_full hT hF hp c bound
  obtain ⟨F2, q2⟩ := links_counted hT hF hp c bound
  let r : (b : Fin c.blocks) × Fin (c.dim b) → S12.IntegerRow _ _ := fun t => (compiledRow c c.rows[t.1][t.2]).compile
  let I : Finset (P881.Expr c × ((b : Fin c.blocks) × Fin (c.dim b))) := (F1 ∪ F2) ×ˢ Finset.univ
  -- wrong discrepancies which do not show at size number `j`
  let A : P881.Expr c × ((b : Fin c.blocks) × Fin (c.dim b)) → ℕ → Set (Ω × MosaicMarks) := fun t j =>
    {z | z ∈ stableChartEvent p c bound ∧ t.1.compile.discrepancy ≠ (r t.2).discrepancy ∧
      (t.1.compile.discrepancy - (r t.2).discrepancy) (P881.coordE p c z j) + (t.1.compile.constant - (r t.2).constant) = 0}
  have hA : ∀ t, Tendsto (fun j => (p.law.prod mosaicMarkLaw) (A t j)) atTop (𝓝 0) := by
    intro t
    by_cases h0 : t.1.compile.discrepancy = (r t.2).discrepancy
    · simp [A, h0]
    refine (h Ω p hp c bound (fun i => (t.1.compile.discrepancy - (r t.2).discrepancy) (Pi.single i 1))
      (t.1.compile.constant - (r t.2).constant) fun h1 => h0 ?_).congr fun j => ?_
    · refine sub_eq_zero.1 (P550.linear_eq_of_single _ _ fun i => ?_)
      simpa using congrFun h1 i
    · congr 1
      ext z
      simp only [A, mem_ofPred_eq, ← P881.linear_sum]
      exact ⟨fun h => ⟨h.1, h0, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hU : Tendsto (fun j => (p.law.prod mosaicMarkLaw) (⋃ t ∈ I, A t j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun j => measure_biUnion_finset_le I fun t => A t j
    simpa using tendsto_finsetSum I fun t _ => hA t
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [q1, q2, relation_free hT hF G hp c bound, measure_eq_zero_iff_ae_notMem.1 (null_of_late hU)] with z a1 a2 a3 a4
  rintro ⟨hz, hf⟩
  have hs : z ∈ stableChartEvent p c bound := hz
  have a5 : ∀ᶠ j in atTop, ∀ t ∈ I, t.1.compile.first ≠ (r t.2).first →
      (t.1.compile.first - (r t.2).first) (P881.coordY p c z j) + (t.1.compile.discrepancy - (r t.2).discrepancy) (P881.coordE p c z j) +
        (t.1.compile.constant - (r t.2).constant) ≠ 0 := by
    refine (Finset.eventually_all I).2 fun t _ => ?_
    by_cases h0 : t.1.compile.first = (r t.2).first
    · exact .of_forall fun j h => absurd h0 h
    · exact (a3 hs _ _ _ (sub_ne_zero.2 h0)).mono fun j hj _ => hj
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := ((not_eventually.1 a4).and_eventually ((a1 hs).and ((a2 hz).and (hf.and (a5.and hs))))).exists
  have hx : c.Realized (p.finite j z.1) (p.scale j) z.2 := j6.2
  refine hn (absorbs_of_sample hc hx (fun b i hr => ?_) j4)
  -- a formula which is right at this sample is the compiled row
  have key : ∀ e ∈ F1 ∪ F2, slotRowValue c.key (p.finite j z.1) (p.scale j) z.2 c.rows[b][i] =
      some (e.eval (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e) →
      e.compile = (compiledRow c c.rows[b][i]).compile := by
    intro e he hv
    have ht : (e, ⟨b, i⟩) ∈ I := Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
    have h1 := Option.some.inj ((compiledProgram_exact c hc _ _ _ hx b i).symm.trans hv)
    change (compiledRow c c.rows[b][i]).eval _ _ = _ at h1
    rw [← S12.compile_eval, ← S12.compile_eval] at h1
    exact row_eq _ _ _ _ h1 (j5 _ ht) fun h0 h => j1 (mem_iUnion₂.2 ⟨_, ht, hs, h0, h⟩)
  have hk : IsTerminalRow c.rows[b][i] ∨ IsLinkRow c.rows[b][i] := by
    cases hq : c.rows[b][i] with
    | terminal t => exact .inl ⟨t, rfl⟩
    | transport s t rev k => exact .inr ⟨s, t, rev, k, .inl rfl⟩
    | threshold s t rev k => exact .inr ⟨s, t, rev, k, .inr rfl⟩
    | _ => rw [hq] at hr; simp [SlotRowQuery.isRetainedCoordinate] at hr
  rcases hk with hk | hk
  · obtain ⟨e, he, hv, hw⟩ := j2 b i hk
    exact ⟨e, key e (Finset.mem_union_left _ he) hv, hw⟩
  · obtain ⟨e, he, hv, hw⟩ := j3 b i hk
    exact ⟨e, key e (Finset.mem_union_right _ he) hv, hw⟩

end

/-! ### One block -/

theorem one_block {c : FiniteChartCode} (h : c.blocks = 1) (b b' : Fin c.blocks) : b = b' := by
  have h2 := b.2; have h3 := b'.2
  exact Fin.ext (by omega)

/-- With one block the lattice splits for trivial reasons. -/
theorem separable_one {c : FiniteChartCode} (h : c.blocks = 1) (hc : c.Compilable) (ha : c.Absorbs) (hg : ∀ g ∈ c.groups, g.Nodup) : c.Separable := by
  have hB := one_block h
  first
    | refine ⟨hc,?_,⟨⟨P553.retained_surjective c hc,hg⟩,fun b b' _ _ _ => hB b b'⟩,ha⟩
    | refine ⟨hc,?_,⟨P553.retained_surjective c hc,fun b b' _ _ _ => hB b b'⟩,ha⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y,rfl⟩ b _
    exact ⟨y,rfl⟩
  · intro w hw
    obtain ⟨y,hy⟩ := hw ⟨0,by omega⟩ trivial
    refine ⟨y,funext fun b' => ?_⟩
    obtain rfl := hB ⟨0,by omega⟩ b'
    exact hy

end one

/-- The six pieces about macroscopic relations. -/
theorem macro_pieces (hT : S48.TreeExists) (hF : S48.FanTheorem) : P1629.MacroPieces :=
  ⟨CriticalFK.P1733.Gap1_of, CriticalFK.P1734.twoSides_closed, CriticalFK.P1735.Gap3_of, CriticalFK.P1736.Gap4_of hT hF, CriticalFK.P1737.Gap5_of hT hF, CriticalFK.P1738.Gap6_of hT hF⟩

/-- The discrepancies spread out (pieces as in `P2067.NormalCompilation_of`). -/
theorem spread (h1 : S48.TreeExists) (h2 : S48.FanTheorem) (h3 : PrimaryExtractionExists) (h4 : MosaicLimitsExist) : P1629.RingSpread := by
  have hf : P1629.SpreadFree := (@CriticalFK.P1794.Gap11_of h3 h4) CriticalFK.P1777.Gap1_of CriticalFK.P1778.Gap2_of CriticalFK.P1779.Gap3_of CriticalFK.P1780.Gap4_of CriticalFK.P1781.Gap5_of CriticalFK.P1782.Gap6_of CriticalFK.P1335.Central_of
  exact P1629.ringSpread_of hf ((@CriticalFK.P1796.Gap13_of h1 h2) CriticalFK.P1612.Gap1_of CriticalFK.P1613.Gap2_of CriticalFK.P1614.Gap3_of CriticalFK.P1615.Gap4_of CriticalFK.P1616.Gap5_of CriticalFK.P1617.Gap6_of CriticalFK.P1618.Gap7_of CriticalFK.P1795.Gap12_of hf)

/-- **At almost every point: a stable normal code with one block and free slots is separable.** -/
theorem separable_ae (h1 : S48.TreeExists) (h2 : S48.FanTheorem) (h3 : PrimaryExtractionExists) (h4 : MosaicLimitsExist) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c bound, (ω,m) ∈ stableChartEvent p c bound →
      P1629.Normal c → c.blocks = 1 → (∀ g ∈ c.groups, g.Nodup) → (∀ᶠ j in atTop, P1629.Free c (p.finite j ω) (p.scale j) m) → c.Separable := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have G := macro_pieces h1 h2
  have hR := spread h1 h2 h3 h4
  have hi : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c bound, (ω,m) ∈ stableChartEvent p c bound → P867.Rows c → c.Independent := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c bound, z ∈ stableChartEvent p c bound → P867.Rows c → c.Independent) ?_
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : P867.Rows c ∧ ¬ c.Independent
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P1629.null_rows h1 h2 G hR hp hm c hc.1 hc.2 bound)] with z hz h
      exact absurd h hz
    · exact .of_forall fun z _ h => by_contra fun h' => hc ⟨h,h'⟩
  have hab : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ c bound, (ω,m) ∈ stableChartEvent p c bound → c.Compilable → (∀ᶠ j in atTop, P1629.Free c (p.finite j ω) (p.scale j) m) → c.Absorbs := by
    refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c bound, z ∈ stableChartEvent p c bound → c.Compilable → (∀ᶠ j in atTop, P1629.Free c (p.finite j z.1) (p.scale j) z.2) → c.Absorbs) ?_
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun bound => ?_
    by_cases hc : c.Compilable ∧ ¬ c.Absorbs
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (absorbs_null h1 h2 G hR (P1629.extr_of hp hm) c hc.1 bound hc.2)] with z hz k1 _ k2
      exact absurd ⟨k1,k2⟩ hz
    · exact .of_forall fun z _ h _ => by_contra fun h' => hc ⟨h,h'⟩
  filter_upwards [(@CriticalFK.P1800.Gap4_of h1 h2) Ω p hp hm, (@CriticalFK.P1801.Gap5_of h1 h2) Ω p hp hm, (@CriticalFK.P1802.Gap6_of h1 h2) Ω p hp hm, hi, hab] with ω a1 a2 a3 a4 a5
  filter_upwards [a1,a2,a3,a4,a5] with m b1 b2 b3 b4 b5 c bound hs hn hb hg hf
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := (hs : ∀ᶠ j in atTop, _).mono fun _ hj => hj.2
  have w1 := b1 c hr hn
  have w2 := b2 c hr hn w1
  have R := P1629.rows_at CriticalFK.P1803.Gap7_of CriticalFK.P1804.Gap8_of CriticalFK.P1805.Gap9_of CriticalFK.P1793.Gap10_of hn w1 w2 (b3 c hr hn w1 w2)
  have hc : c.Compilable := ⟨b4 c bound hs R,P550.rows_of_parts c R.1 R.2⟩
  exact separable_one hb hc (b5 c bound hs hc hf) hg

end CriticalFK.P2151
#print axioms CriticalFK.P2151.separable_ae
