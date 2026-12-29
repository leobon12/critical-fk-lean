import CriticalFK.P1629Terminal
import CriticalFK.P1629Uses

/-! P1629: from ONE good sample to `FiniteChartCode.Absorbs`, without any surgery. If the formulas of the rows count ALL slots
(outer and inner, `RowsFull`), an inner slot of the slice `a` which no piece of the block `b` sees (`Free`) shows that
the column of the discrepancy `a` in the block `b` is a value of the first part. The terminal rows are proved
here (`terminals_full`); the transport rows are a gap of the plan. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1629
open I01 P875

section code
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- One of the formulas in `F` gives the row at this sample, and it counts slots: first part and discrepancy part together, for
every weight which vanishes at the slots with a role. (`P1630.RowsBy` says this for even weights only.) -/
def RowsFull (F : Finset (P881.Expr c)) (kind : SlotRowQuery → Prop) : Prop :=
  ∀ (b : Fin c.blocks) (i : Fin (c.dim b)), kind c.rows[b][i] → ∃ e ∈ F,
    slotRowValue c.key x P m c.rows[b][i] =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) ∧
    ∀ w ∈ Full.zero c x P m, Full.reads e x P m w = rowsCount c x P m w b i

def IsTerminalRow (q : SlotRowQuery) : Prop := ∃ t, q = .terminal t
def IsLinkRow (q : SlotRowQuery) : Prop := ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r

/-- Every slice `a` has, for every block `b` to which it does not belong, an inner slot without a role which no piece of `b` uses. -/
def Free : Prop :=
  ∀ (b : Fin c.blocks) (a : Fin c.key.schema.chunks), a ∉ c.localChunks b → ∃ p s,
    pieceWithChunk (finiteMosaicPieces x P c.key.requests m) a = some p ∧ s ∈ sliceLabels p false ∧ ¬ P1630.Taboo c x P m s ∧
    ∀ i ∈ c.groups[b.val]?.getD [], ∀ q, (finiteMosaicPieces x P c.key.requests m)[i]? = some q → ¬ Uses q s

end code

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem RowsFull.weak {F : Finset (P881.Expr c)} {kind} (h : RowsFull c x P m F kind) : P1630.RowsBy c x P m F kind := by
  intro b i hk
  obtain ⟨e, he, h1, h2⟩ := h b i hk
  refine ⟨e, he, h1, fun w hw => ?_⟩
  rw [← h2 w hw.1, Full.reads, show Full.ringDiff c x P m w = 0 from ?_, map_zero, add_zero]
  funext a
  simp only [Full.ringDiff, LinearMap.pi_apply, LinearMap.sub_apply, hw.2 _ a.isLt, sub_self, Pi.zero_apply]

/-- **All terminal rows count their slots** (`P1683.Gap2_of` with the inner sides). -/
theorem terminals_full (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : P1630.Extr p) (c : FiniteChartCode) (bound : ℕ) :
    ∃ F : Finset (P881.Expr c), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      ∀ᶠ j in atTop, RowsFull c (p.finite j z.1) (p.scale j) z.2 F IsTerminalRow := by
  have pp := hp.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hk : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p := by
    rcases hp with hp | ⟨n, hp, -⟩
    · exact .inl hp.1
    · exact .inr ⟨n, hp⟩
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hT := P1514.typical_ae h1 h3 hk hp.limits
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  refine ⟨P1683.box _ _ ((P1683.reqs c).length + 2 + (P1683.reqs c).length), ?_⟩
  filter_upwards [hT', P1160.quiet_ae mt (hT.mono fun ω h => h.2)] with z a1 a2 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  filter_upwards [hR, P1514.sit_ev H, P1683.clean_ev H] with j k1 k2 k3 b i ⟨t, ht⟩
  obtain ⟨a, u, hr⟩ := P1683.row_request k1 ht
  obtain ⟨v, q1, e, q2, q3, q4⟩ := Full.terminal_row (P865.adm_of k1.1) k2 k3 hr
  refine ⟨e, q2, ?_, fun w hw => ?_⟩
  · rw [ht, q1, q3]
  · rw [q4 w hw]
    change _ = P875.countOf c.key.requests _ _ _ c.rows[b][i] w
    rw [ht]

/-- **One good sample gives `Absorbs`.** -/
theorem absorbs_of_sample (hc : c.Compilable) (hx : c.Realized x P m)
    (hrow : ∀ (b : Fin c.blocks) (i : Fin (c.dim b)), c.rows[b][i].isRetainedCoordinate = false →
      ∃ e : P881.Expr c, e.compile = (compiledRow c c.rows[b][i]).compile ∧
        ∀ w ∈ Full.zero c x P m, Full.reads e x P m w = rowsCount c x P m w b i)
    (hf : Free c x P m) : c.Absorbs := by
  intro b a ha
  obtain ⟨p, s, hp, hs, hT, hon⟩ := hf b a ha
  have hw : (Finsupp.single s 1 : Weight) ∈ Full.zero c x P m := fun n hn =>
    Finsupp.single_eq_of_ne fun h => hT (h ▸ hn)
  -- the slot changes the discrepancy `a` only
  have hpS : p ∈ P1685.Slices c x P m := List.mem_of_getElem? hp
  have hfine := (P1685.slice_fine hx hpS).1
  have hd : Full.ringDiff c x P m (Finsupp.single s 1) = Pi.single a 1 := by
    funext a'
    simp only [Full.ringDiff, LinearMap.pi_apply, LinearMap.sub_apply, ringCount]
    by_cases haa : a' = a
    · subst haa
      rw [hp, Pi.single_eq_same]
      simp only [P1685.total_one]
      rw [List.count_eq_one_of_mem (P1685.slice_nodup hfine false) hs,
        List.count_eq_zero_of_not_mem fun h => P1685.sides_apart hfine h hs]
      norm_num
    · rw [Pi.single_eq_of_ne haa]
      cases hp' : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) a' with
      | none => simp
      | some p' =>
        have h0 : ∀ o, s ∉ sliceLabels p' o := fun o h =>
          P1685.slices_apart hx (fun h => haa (Fin.ext h)) hp' hp h hs
        simp only [P1685.total_one]
        rw [List.count_eq_zero_of_not_mem (h0 _), List.count_eq_zero_of_not_mem (h0 _), sub_self]
  -- no row of the block sees it
  have h0 : ∀ i, rowsCount c x P m (Finsupp.single s 1) b i = 0 := by
    intro i
    by_contra hne
    obtain ⟨j, hj, q, hq, hO⟩ := (row_good hx b i hT).2 hne
    exact hon j hj q hq hO
  refine ⟨-coordinateCount c x P m (Finsupp.single s 1), ?_⟩
  funext i
  have key : (compiledRow c c.rows[b][i]).compile.first (coordinateCount c x P m (Finsupp.single s 1)) +
      (compiledRow c c.rows[b][i]).compile.discrepancy (Pi.single a 1) = 0 := by
    by_cases hr : c.rows[b][i].isRetainedCoordinate = true
    · have hc' : P876.Compilable c := (P1630.compilable_eq c).symm ▸ hc
      have h1 := retained_count c x P m hc' b i hr (Finsupp.single s 1)
      rw [P1630.program_eq, h0] at h1
      have hk := P553.retained_key_mem c hc b _ (List.getElem_mem i.isLt) hr
      have hl := List.idxOf_lt_length_iff.mpr hk
      have h3 := P553.retained_compiled c hc b i hr ⟨_, hl⟩ (List.getElem_idxOf hl)
      have h4 : (compiledRow c c.rows[b][i]).compile.discrepancy = 0 := by rw [h3]; rfl
      rw [h4, LinearMap.zero_apply, add_zero]
      exact h1
    · obtain ⟨e, h1, h2⟩ := hrow b i (by simpa using hr)
      rw [← h1, ← hd]
      exact (h2 _ hw).trans (h0 i)
  change (compiledRow c c.rows[b][i]).compile.first (-_) = (compiledRow c c.rows[b][i]).compile.discrepancy (Pi.single a 1)
  rw [map_neg]
  linarith

end CriticalFK.P1629
#print axioms CriticalFK.P1629.terminals_full
#print axioms CriticalFK.P1629.absorbs_of_sample
