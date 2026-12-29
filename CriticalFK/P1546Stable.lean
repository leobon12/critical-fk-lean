import CriticalFK.P1630Close

/-! P1546: the pieces of Lemma 7.11 for EVERY typical chart, retained by buffers or not. The proofs of `P1630.Gap2`,
`Gap3`, `Gap5` to `Gap8` use of `P878.Supported` only the stable event; they are repeated here with this hypothesis. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1546
open I01

section basics
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem marks_sfinite : SFinite mosaicMarkLaw := by
  have := P657.seeds_probability
  unfold mosaicMarkLaw; infer_instance

theorem realized_ev {c : FiniteChartCode} {bound : ℕ} {z : Ω × MosaicMarks} (hz : z ∈ stableChartEvent p c bound) :
    ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := Eventually.mono hz fun _ hj => hj.2

/-- `Q` holds at almost every stable sample of the chart. -/
def Often (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (Q : Ω × MosaicMarks → Prop) : Prop :=
  ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound → Q z

/-- The same, from some size on. -/
def Ev (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (Q : PalmSample → ℝ → MosaicMarks → Prop) : Prop :=
  Often p c bound fun z => ∀ᶠ j in atTop, Q (p.finite j z.1) (p.scale j) z.2
end basics

section terminal
open S08 P1153 P1374 P1160 P865 P1514 P873 P1683
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Terminal rows, as `P1683.Gap2_of`. -/
theorem terminal_rows (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Often p c bound fun z => ∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop,
      P1630.RowsBy c (p.finite j z.1) (p.scale j) z.2 F fun q => ∃ t, q = .terminal t := by
  have pp := hp.prob
  have := marks_sfinite
  have hk : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p := by
    rcases hp with hp | ⟨n, hp, -⟩
    · exact .inl hp.1
    · exact .inr ⟨n, hp⟩
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hT := typical_ae h1 h3 hk hp.limits
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  filter_upwards [hT', quiet_ae mt (hT.mono fun ω h => h.2)] with z a1 a2 hz
  have hR := realized_ev hz
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  refine ⟨box _ _ ((P1683.reqs c).length + 2 + (P1683.reqs c).length), ?_⟩
  filter_upwards [hR, sit_ev H, clean_ev H] with j k1 k2 k3 b i ⟨t, ht⟩
  obtain ⟨a, u, hr⟩ := row_request k1 ht
  obtain ⟨v, q1, e, q2, q3, q4⟩ := terminal_row (adm_of k1.1) k2 k3 hr
  refine ⟨e, q2, ?_, fun w hw => ?_⟩
  · rw [ht, q1, q3]
  · rw [q4 w hw]
    change _ = P875.countOf c.key.requests _ _ _ c.rows[b][i] w
    rw [ht]
end terminal

section transport
open P965 P1514 P1683 P1684
open P865 hiding reqs
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Transport and threshold rows, as `P1684.Gap3_from`. -/
theorem transport_rows (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Often p c bound fun z => ∃ F : Finset (P881.Expr c), ∀ᶠ j in atTop,
      P1630.RowsBy c (p.finite j z.1) (p.scale j) z.2 F
        fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r := by
  have pp := hp.prob
  have := marks_sfinite
  have hk := extraction_of hp
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hT := typical_ae h1 h3 hk hp.limits
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  have hW : ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 c.key.requests z.2 → Spread p z.1 c.key.requests z.2 :=
    (P1338.good_ae h1 h3 hk hp.limits c.key.requests).mono fun _ h1 h2 => spread_of (h1 h2)
  filter_upwards [hT', P1160.quiet_ae mt (hT.mono fun ω h => h.2), hW] with z a1 a2 a3 hz
  have hR := realized_ev hz
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := a3 (hR.mono fun j hj => hj.1)
  have W : ∀ᶠ j in atTop, ∀ i < (P881.reqs c).length, ∀ k < 2, ∀ i' < (P881.reqs c).length, ∀ k' < 2,
      Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (lots c) i k i' k'
  refine ⟨box1 _ _ (rowd c), ?_⟩
  filter_upwards [hR, sit_ev H, clean_ev H, W] with j k1 k2 k3 k4
  exact rows_of k1 (nice_of k1 k2 k3) fun i k i' k' h1 h2 h3 h4 => k4 i h1 k h2 i' h3 k' h4
end transport

section units
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Outer slices, as `P1686.Gap5_of`. -/
theorem outer_units (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Ev p c bound fun x P m => P1630.Straddles c x P m 0 := by
  have := hp.prob
  have := marks_sfinite
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.base h1 h3),
    Measure.quasiMeasurePreserving_fst.ae hp.mesh] with z g hM hs
  exact P1686.sample_straddles g hM.2.2.2.2 (realized_ev hs)

/-- Bridges, as `P1687.Gap6_of`. -/
theorem bridge_units (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Ev p c bound fun x P m => P1630.Uncut c x P m := by
  have hE : P965.Extraction p := P1684.extraction_of hp
  have hm := hp.limits
  have X : P964.Ext p := by
    rcases hE with h | ⟨n, h⟩
    · exact P964.ext_raw hT hF ⟨h, hm⟩
    · exact P964.ext_exact hT hF h
  have := X.prob
  have := marks_sfinite
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  have t0 := P1648.tame_false hT hF
  have tt : P1645.SeenTame true := P1681.Gap8_of hT hF t0
  have h1 := P1674.Gap1_of hT hF
  have h2 := P1675.Gap2_of
  filter_upwards [P1644.set3_ae hT hF hE hm, hb, t0 Ω p hE hm c.key.requests, P1681.generic_ae p X.finite c.key.requests,
    P1645.setting_ae hT hF tt hE hm c.key.requests, P1648.tops_fixed hT hF Ω p hE hm c.key.requests,
    P1680.site_ae hT hF h1 (P1645.equal_of hT hF h1) (P1677.Gap4_of P1676.Gap3_of h2) (P1679.Gap6_of hT hF P1678.Gap5_of) h2 hE hm c.key.requests]
    with z a1 a2 a3 a4 a5 a6 a7 hz
  have hR := realized_ev hz
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  exact P1687.spot_uncut ⟨⟨a5 ha, ha, a6 ha⟩, a7 ha, ⟨a1.ready, a2, ha, a3 ha, a4⟩, a1⟩ hR

open P1688 in
/-- Fresh marks, as `P1688.Gap7_of`. -/
theorem mark_units (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Ev p c bound fun x P m => P1630.Straddles c x P m 2 := by
  have hE : P965.Extraction p := P1684.extraction_of hp
  by_cases hs : Tendsto p.scale atTop atTop
  swap
  · filter_upwards [P1645.setting_ae hT hF (P1647.tame_of hT hF (P1681.Gap8_of hT hF)) hE hp.limits c.key.requests] with z h1 hz
    exact (hs (h1 ((realized_ev hz).mono fun j hj => hj.1)).ready.base.scale).elim
  filter_upwards [P1645.setting_ae hT hF (P1647.tame_of hT hF (P1681.Gap8_of hT hF)) hE hp.limits c.key.requests,
    P1648.tops_fixed hT hF Ω p hE hp.limits c.key.requests, quiet hp hs c.key.requests,
    Measure.quasiMeasurePreserving_fst.ae (targets_ae hp)] with z h1 h2 Q ht hz
  have hR := realized_ev hz
  have hA : eventuallyAdmissible p z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  have E : P1647.Env p z.1 c.key.requests z.2 := ⟨h1 hA, hA, fun n t u s => h2 hA n t u s⟩
  have far : ∀ᶠ j in atTop, ∀ k ∈ c.key.marks.toFinset,
      Far (pcs p z.1 c.key.requests z.2 j) c.key.requests k.1 (tgts c k.1) (P1686.few c + 1) k.2 :=
    (Finset.eventually_all _).2 fun k hk => far_ev E ht (hR.mono fun j hj => mark_born hj (List.mem_toFinset.1 hk)) Q _ _ _
  filter_upwards [hR, far, P1514.sit_ev (P1647.typ_of E.set)] with j hx hf S
  exact straddles_of_far hx S fun b i hb => hf (b, i) (List.mem_toFinset.2 hb)

open P1689 in
/-- Ends of sweeps, as `P1689.Gap8_of`. -/
theorem sweep_units (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P1630.Extr p) (c : FiniteChartCode)
    (bound : ℕ) : Ev p c bound fun x P m => P1630.Straddles c x P m 3 := by
  have hE : P965.Extraction p := P1684.extraction_of hp
  filter_upwards [P1644.set3_ae h1 h3 hE hp.limits] with z S hz
  have hR := realized_ev hz
  have grow : ∀ᶠ j in atTop, ∀ i0 ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ s a t u,
      (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u) →
      P965.low (p.finite j z.1) a (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a t)
        (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a u) s + P1686.few c <
      P965.sideLen (p.finite j z.1) a (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a u) s := by
    refine (Finset.eventually_all _).2 fun i0 _ => ?_
    by_cases h : ∃ a t u, (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u)
    · obtain ⟨a, t, u, hi⟩ := h
      filter_upwards [sweep_grows S (hR.mono fun j hj => hj.1) hi .left (P1686.few c),
        sweep_grows S (hR.mono fun j hj => hj.1) hi .right (P1686.few c)] with j q1 q2 s a' t' u' hi'
      cases hi.symm.trans hi'
      cases s
      · exact q1
      · exact q2
    · exact .of_forall fun j s a t u hi => (h ⟨a, t, u, hi⟩).elim
  filter_upwards [hR, grow] with j hx hg i hi
  obtain ⟨s, k, hk⟩ : ∃ s k, c.key.schema.first[i] = sweepKey s k := by
    cases h : c.key.schema.first[i] with
    | sweepLeft k => exact ⟨.left, k, rfl⟩
    | sweepRight k => exact ⟨.right, k, rfl⟩
    | outer _ | freshMark _ _ | bridge _ => rw [h] at hi; simp [P553.coordinateFamily] at hi
  obtain ⟨i0, a, t, u, h0, hj⟩ := key_sweep (hk ▸ List.getElem_mem i.isLt)
  exact weight hx hk h0 hj (hg i0 (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h0).1) s a t u h0)
end units

end CriticalFK.P1546
#print axioms CriticalFK.P1546.terminal_rows
#print axioms CriticalFK.P1546.transport_rows
#print axioms CriticalFK.P1546.bridge_units
#print axioms CriticalFK.P1546.mark_units
#print axioms CriticalFK.P1546.sweep_units
