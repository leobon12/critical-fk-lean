import CriticalFK.P225Follow
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N78_MctGlu
import IGBlueprint.Lib.N11_4CardMVisit
import CriticalFK.P226Marginals

/-!
# P225: one Borel set of good samples for the words of the protected tests

`tw b`: the words of the tests: `adjacent (-1) (-1)`, or total weight `-1` from the points `-l < 0 < r` on.
`exists_good`: a Borel set `S` of pairs (code of the word, field), of full measure for every such word, on which the sampled
path is a simple chord which misses the marks, and two members of which follow each other (`GoSet`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N42_1Fin (Reg sampler)

abbrev WCode := Bool × ℝ × ℝ

/-- The word of a code. -/
def tw (b : WCode) : Word := if b.1 then ⟨[(-b.2.1, -1)], [(b.2.2, -1)]⟩ else Word.adjacent (-1) (-1)

def WCode.valid (b : WCode) : Prop := b.1 = true → 0 < b.2.1 ∧ 0 < b.2.2

theorem tw_false (b : WCode) (h : b.1 = false) : tw b = Word.adjacent (-1) (-1) := by simp [tw, h]
theorem tw_true (b : WCode) (h : b.1 = true) : tw b = ⟨[(-b.2.1, -1)], [(b.2.2, -1)]⟩ := by simp [tw, h]

theorem tw_legal {b : WCode} (hb : b.valid) : (tw b).legal := by
  rcases h : b.1 with _ | _
  · rw [tw_false b h]; exact P226.ordinaryWord_legal
  · obtain ⟨h1, h2⟩ := hb h
    rw [tw_true b h]
    refine ⟨?_, fun s r hr => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> try intro j
      all_goals first
        | (intro _; have hi := i.2; have hj := j.2; simp only [List.length_cons, List.length_nil] at hi hj; obtain rfl : i = j := Fin.ext (by omega); exact le_rfl)
        | (have hi := i.2; simp at hi; simp [Word.xL, Word.xR]; linarith)
    · cases s <;> simp [Word.cum, Word.atSide, Side.select] <;> split_ifs <;> norm_num
      all_goals exact (Finset.card_fin 1).le

theorem measurable_tw : Measurable tw := by
  have h1 : Measurable fun b : WCode => (⟨[(-b.2.1, -1)], [(b.2.2, -1)]⟩ : Word) := by
    refine StageLaw.measurable_of_comap (F := fun w : Word => (w.left, w.right)) ?_
    exact (N4_6.measurable_ofFn (n := 1) fun _ => (measurable_snd.fst.neg).prodMk measurable_const).prodMk
      (N4_6.measurable_ofFn (n := 1) fun _ => (measurable_snd.snd).prodMk measurable_const)
  unfold tw
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) h1 measurable_const

/-- The sampled stage. -/
def smp (b : WCode) (h : HField) : Stage := sampleStage (4, tw b, h)

theorem measurable_smp : Measurable fun q : WCode × HField => smp q.1 q.2 :=
  sampler.1.comp (measurable_const.prodMk ((measurable_tw.comp measurable_fst).prodMk measurable_snd))

/-- The two marks of a code, as a closed set of the sphere. -/
def mk2 (b : WCode) : Set Sph := {realPt (-b.2.1), realPt b.2.2}

theorem setRec_mk2 : N78_Mct.SetRec mk2 := by
  refine ⟨fun b => ((Set.finite_singleton _).insert _).isClosed, fun B hB => ?_⟩
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have e : {b : WCode | (mk2 b ∩ B).Nonempty} = {b | realPt (-b.2.1) ∈ B} ∪ {b | realPt b.2.2 ∈ B} := by
    ext b
    constructor
    · rintro ⟨p, rfl | rfl, hp⟩
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (h | h)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
  rw [e]
  exact ((hB.preimage hc).measurableSet.preimage measurable_snd.fst.neg).union
    ((hB.preimage hc).measurableSet.preimage measurable_snd.snd)

theorem tw_marks_true {b : WCode} (h : b.1 = true) {x : ℝ} (hx : x ∈ (tw b).marks) (h0 : x ≠ 0) : x = -b.2.1 ∨ x = b.2.2 := by
  rw [tw_true b h] at hx
  rcases hx with hx | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact absurd hx h0
  · left; have hi := i.2; simp at hi; simp [Word.xL]
  · right; have hi := i.2; simp at hi; simp [Word.xR]

theorem tw_marks_mem {b : WCode} (h : b.1 = true) : -b.2.1 ∈ (tw b).marks ∧ b.2.2 ∈ (tw b).marks := by
  rw [tw_true b h]
  exact ⟨Or.inr (Or.inl ⟨⟨0, by simp⟩, by simp [Word.xL]⟩), Or.inr (Or.inr ⟨⟨0, by simp⟩, by simp [Word.xR]⟩)⟩

theorem Word_adj_aux (i : Fin 1) : (([((0 : ℝ), (-1 : ℝ))] : List (ℝ × ℝ)).get i).1 = 0 := by fin_cases i; rfl

theorem tw_marks_false {b : WCode} (h : b.1 = false) {x : ℝ} (hx : x ∈ (tw b).marks) : x = 0 := by
  rw [tw_false b h] at hx
  rcases hx with hx | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hx
  · exact Word_adj_aux i
  · exact Word_adj_aux i

/-- What is used of a good sample. -/
structure GoodSample (E : Set StS) (b : WCode) (h : HField) : Prop where
  valid : b.valid
  mem : (tw b, (smp b h, h)) ∈ E
  simple : (smp b h).path.Simple
  chord : halfChord (smp b h).path
  marks : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, x ≠ 0 → (smp b h).path.run t = realPt x → x ∉ (tw b).marks

/-- **One Borel set of good samples.** -/
theorem exists_good : ∃ E : Set StS, GoSet 4 E ∧ (∀ w X g, (w, (X, g)) ∈ E → Reg w X ∧ 0 < X.life) ∧ FullL 4 E ∧
    ∃ S : Set (WCode × HField), MeasurableSet S ∧ (∀ b : WCode, b.valid → ∀ᵐ h ∂(tw b).field 4, (b, h) ∈ S) ∧
      ∀ b h, (b, h) ∈ S → GoodSample E b h := by
  have hk : ordinary 4 := ⟨by norm_num, le_rfl⟩
  obtain ⟨E, hE, hreg, hgo⟩ := localGo hk
  refine ⟨E, hgo, hreg, hE, ?_⟩
  have hpath : Measurable fun q : WCode × HField => Curve.ofRaw (PathMeasurable.raw (smp q.1 q.2)) :=
    PathMeasurable.measurable_path'.comp measurable_smp
  let A : Set (WCode × HField) := {q | q.1.valid} ∩ ({q | (tw q.1, (smp q.1 q.2, q.2)) ∈ E} ∩
    ({q | (Curve.ofRaw (PathMeasurable.raw (smp q.1 q.2))).Simple} ∩
    ({q | halfChord (Curve.ofRaw (PathMeasurable.raw (smp q.1 q.2)))} ∩
    ({q | (Curve.ofRaw (PathMeasurable.raw (smp q.1 q.2))).firstTime (mk2 q.1) = 1} ∪ {q | q.1.1 = false}))))
  have hreal : ∀ {b : WCode} {h : HField}, (tw b, (smp b h, h)) ∈ E →
      (smp b h).path = Curve.ofRaw (PathMeasurable.raw (smp b h)) := fun hm =>
    PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hreg _ _ _ hm).1.gen)
  refine ⟨A, ?_, fun b hb => ?_, fun b h hbh => ?_⟩
  · refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ((hpath N4_5I.measurableSet_simple).inter
      ((hpath N11_4.measurableSet_halfChord_c).inter (MeasurableSet.union ?_ ?_))))
    · have e : {q : WCode × HField | q.1.valid} = {q | q.1.1 = false} ∪ ({q | 0 < q.1.2.1} ∩ {q | 0 < q.1.2.2}) := by
        ext ⟨⟨b, l, r⟩, h⟩; cases b <;> simp [WCode.valid]
      rw [e]
      exact (measurable_fst.fst (measurableSet_singleton false)).union
        ((measurableSet_lt measurable_const measurable_fst.snd.fst).inter (measurableSet_lt measurable_const measurable_fst.snd.snd))
    · exact ((measurable_tw.comp measurable_fst).prodMk (measurable_smp.prodMk measurable_snd)) hE.1
    · have h1 : Measurable fun x : WCode × Curve => x.2.firstTime (mk2 x.1) :=
        measurable_of_tendsto_metrizable (N78_Mct.measurable_time setRec_mk2)
          (tendsto_pi_nhds.2 fun x => N78_Mct.time_lim x.2 (setRec_mk2.1 x.1))
      exact (h1.comp (measurable_fst.prodMk hpath)) (measurableSet_singleton 1)
    · exact measurable_fst.fst (measurableSet_singleton false)
  · have hl := tw_legal hb
    have hr := N5_2.ready_of_legal hl
    have hsamp : Sampler sampleStage := sampler
    have h1 := N7_4.ae_sampleStage_of_coupled hk hr hsamp (Q := fun a g => (tw b, (a, g)) ∈ E) (hE.2 _ hl)
    have h2' : ∀ᵐ z ∂paired 4 (tw b), z.1.Simple ∧ halfChord z.1 := by
      have e : (paired 4 (tw b)).map Prod.fst = chordal 4 (tw b) := N4_5ZT.paired_fst hk.1 hl.1
      have h3 := N7_4.ae_simple_halfChord_legal hk hl
      rw [← e] at h3
      exact ae_of_ae_map measurable_fst.aemeasurable h3
    have h3 := N7_4.ae_sampleStage_of_paired hk hr hsamp (Q := fun c _ => c.Simple ∧ halfChord c) h2'
    have h4 := fun s => N7_4.ae_sampleStage_of_coupled hk hr hsamp
      (Q := fun a _ => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Side.ray s, a.path.run t = realPt z → -2 < (tw b).cum s |z| ∧ z ∉ (tw b).marks)
      (N7_4.ae_trace_ne_bad_and_marks hk hr s)
    filter_upwards [h1, h3, h4 .left, h4 .right] with h a1 a2 a3 a4
    have e : (smp b h).path = Curve.ofRaw (PathMeasurable.raw (smp b h)) := hreal a1
    have b1 := a2.1
    have b2 := a2.2
    change (smp b h).path.Simple at b1
    change halfChord (smp b h).path at b2
    rw [e] at b1 b2
    refine ⟨hb, a1, b1, b2, ?_⟩
    rcases hb1 : b.1 with _ | _
    · exact Or.inr hb1
    · left
      obtain ⟨hl0, hr0⟩ := hb hb1
      show (Curve.ofRaw (PathMeasurable.raw (smp b h))).firstTime (mk2 b) = 1
      rw [← e]
      have hno : ∀ t ∈ unitInterval, (smp b h).path.run t ∉ mk2 b := by
        intro t ht hm
        have hreal : ∃ x : ℝ, (smp b h).path.run t = realPt x := by rcases hm with hm | hm <;> exact ⟨_, hm⟩
        have ht1 : t ≠ 1 := fun e1 => by
          obtain ⟨x, hx⟩ := hreal
          rw [e1] at hx
          exact OnePoint.infty_ne_coe _ (a2.2.2.1.symm.trans hx)
        have ht0 : t ≠ 0 := fun e0 => by
          rw [e0] at hm
          have h0 : (smp b h).path.run 0 = pt 0 := a2.2.1
          rw [h0] at hm
          rcases hm with hm | hm
          · have := Complex.ofReal_eq_zero.1 (OnePoint.coe_injective hm).symm; linarith
          · have := Complex.ofReal_eq_zero.1 (OnePoint.coe_injective hm).symm; linarith
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        rcases hm with hm | hm
        · refine (a3 t ht' (-b.2.1) ?_ hm).2 ?_
          · simpa [Side.ray, Side.sign, Side.select] using hl0
          · exact (tw_marks_mem hb1).1
        · refine (a4 t ht' (b.2.2) ?_ hm).2 ?_
          · simpa [Side.ray, Side.sign, Side.select] using hr0
          · exact (tw_marks_mem hb1).2
      unfold Curve.firstTime
      have : {t ∈ unitInterval | (smp b h).path.run t ∈ mk2 b} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; exact hno t
      rw [this]; simp
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hbh
    have e : (smp b h).path = Curve.ofRaw (PathMeasurable.raw (smp b h)) := hreal a2
    change (Curve.ofRaw (PathMeasurable.raw (smp b h))).Simple at a3
    change halfChord (Curve.ofRaw (PathMeasurable.raw (smp b h))) at a4
    rw [← e] at a3 a4
    refine ⟨a1, a2, a3, a4, fun t ht x hx0 hx hm => ?_⟩
    rcases hb1 : b.1 with _ | _
    · exact hx0 (tw_marks_false hb1 hm)
    · rcases a5 with a5 | a5
      · change (Curve.ofRaw (PathMeasurable.raw (smp b h))).firstTime (mk2 b) = 1 at a5
        rw [← e] at a5
        have h6 : (smp b h).path.firstTime (mk2 b) ≤ t := by
          refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨⟨ht.1.le, ht.2.le⟩, ?_⟩)
          · rintro s (rfl | hs)
            · exact zero_le_one
            · exact hs.1.1
          · rw [hx]
            rcases tw_marks_true hb1 hm hx0 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        rw [a5] at h6
        exact absurd ht.2 (not_lt.2 h6)
      · exact absurd (hb1.symm.trans a5) (by simp)

end CriticalFK.P225
