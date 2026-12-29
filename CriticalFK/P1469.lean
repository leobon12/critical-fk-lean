import CriticalFK.P1469Unique
import CriticalFK.P1468
import CriticalFK.P590Hyp

/-! P1469: `P599.Gap2`. One Borel function of tree and marks is the limit of the entries of the finite cuts, for all extractions of one
kind. As in P1468: for each list P of scales the limit is a Borel function on the set `Hit` of all (tree, marks) which belong to a good sequence at
the scales P; two of these functions agree where both sets meet (`Strong.unique`), and they are glued up to null sets of the one law of
(tree, marks) (`P1468.glue`, `P1468.tree_law`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1469
open S08 I01 P1153 P1159 P1819 P599

/-! ## The Borel set of good sequences -/

theorem entries_standard (c : FiniteChartCode) : StandardBorelSpace (P591.CutEntries c) := by
  have h1 : StandardBorelSpace (Option (Fin c.blocks) → ℕ → EntryMode) := inferInstance
  have h2 : StandardBorelSpace (Option (Fin c.blocks) → ℕ → S12.PrimaryInput) := inferInstance
  exact StandardBorelSpace.prod

/-- Finite maps with the limit entries; tree and marks. -/
abbrev Rec (c : FiniteChartCode) := (S12.PrimaryInput × MosaicMarks) × ((ℕ → PalmSample) × P591.CutEntries c)

/-- A good sequence at the scales P whose entries tend to the given ones. All clauses are Borel. -/
structure Whole (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) (q : Rec c) : Prop where
  sound : Sound c B P (q.2.1, q.1)
  weight : ∀ j, palmWeight (P j) (q.2.1 j) ≠ 0
  long : ∃ r : ℕ, ∀ᶠ j in atTop, P560.LongParts c (finiteChartCut c (q.2.1 j) (P j) q.1.2) (1 / ((r : ℝ) + 1))
  seeds : ∀ a, ∃ r : ℕ, ∀ᶠ j in atTop, P560.SeedGap (q.2.1 j) a (1 / ((r : ℝ) + 1))
  lim : Tendsto (fun j => (finiteChartCut c (q.2.1 j) (P j) q.1.2).2) atTop (𝓝 q.2.2)

theorem whole_measurable (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ) :
    MeasurableSet {q | Whole c B P q} := by
  have i1 := (P591.entries_nice c).borel
  have i2 := (P591.entries_nice c).metric
  have i3 := (P591.entries_nice c).second
  have hx : ∀ j, Measurable fun q : Rec c => q.2.1 j := fun j => (measurable_pi_apply j).comp measurable_snd.fst
  have hcut : ∀ j, Measurable fun q : Rec c => finiteChartCut c (q.2.1 j) (P j) q.1.2 := fun j =>
    P599.Cut.cut_comp P967.cut_borel c (P j) (hx j) measurable_fst.snd
  have m1 : MeasurableSet {q : Rec c | Sound c B P (q.2.1, q.1)} :=
    measurableSet_setOfPred.2 ((sound_measurable c hB P).comp (measurable_snd.fst.prodMk measurable_fst))
  have m2 : MeasurableSet {q : Rec c | ∀ j, palmWeight (P j) (q.2.1 j) ≠ 0} := by
    rw [ofPred_forall]
    exact .iInter fun j => (((P659.palmWeight_measurable (P j)).comp (hx j)) (measurableSet_singleton 0)).compl
  have m3 : MeasurableSet {q : Rec c | ∃ r : ℕ, ∀ᶠ j in atTop, P560.LongParts c (finiteChartCut c (q.2.1 j) (P j) q.1.2) (1 / ((r : ℝ) + 1))} :=
    measurableSet_setOfPred.2 (Measurable.exists fun r => ev_measurable fun j =>
      measurableSet_setOfPred.1 (hcut j (P560.longParts_measurable c _)))
  have m4 : MeasurableSet {q : Rec c | ∀ a, ∃ r : ℕ, ∀ᶠ j in atTop, P560.SeedGap (q.2.1 j) a (1 / ((r : ℝ) + 1))} :=
    measurableSet_setOfPred.2 (Measurable.forall fun a => Measurable.exists fun r => ev_measurable fun j => by
      have h := (hx j (P1692.bad_measurable a (1 / ((r : ℝ) + 1)))).compl
      refine measurableSet_setOfPred.1 ?_
      convert h using 1
      ext q; simp)
  have m5 : MeasurableSet {q : Rec c | Tendsto (fun j => (finiteChartCut c (q.2.1 j) (P j) q.1.2).2) atTop (𝓝 q.2.2)} :=
    measurableSet_tendsto_fun (fun j => (hcut j).snd) measurable_snd.snd
  convert m1.inter (m2.inter (m3.inter (m4.inter m5))) using 1
  ext q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- What a good tree has. -/
def Fit (t : S12.PrimaryInput) : Prop := (TreeGood t ∧ Apart t) ∧ P560.Fine t ∧ P1694.Proper t

theorem Whole.strong {c : FiniteChartCode} {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, Fit t) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    {q : Rec c} (h : Whole c B P q) : Strong c P q.2.1 q.1.1 q.1.2 where
  track := Sound.track (fun t ht => (hg t ht).1) hP h.sound
  fine := (hg _ h.sound.1).2.1
  proper := (hg _ h.sound.1).2.2
  weight := h.weight
  long := let ⟨r, hr⟩ := h.long; ⟨_, by positivity, hr⟩
  seeds a := let ⟨r, hr⟩ := h.seeds a; ⟨_, by positivity, hr⟩

/-- The limit entries are determined by tree and marks, for any two lists of scales. -/
theorem Whole.eq {c : FiniteChartCode} (hc : c.Separable) {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, Fit t) {P P' : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hP' : Tendsto P' atTop atTop) {v y y'} (h : Whole c B P (v, y)) (h' : Whole c B P' (v, y')) : y.2 = y'.2 :=
  (h.strong hg hP).unique hc (h'.strong hg hP') tendsto_id tendsto_id h.lim h'.lim

/-- Tree and marks which belong to a good sequence at the scales P. -/
def Hit (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) : Set (S12.PrimaryInput × MosaicMarks) := {v | ∃ y, Whole c B P (v, y)}

theorem hit_null (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ)
    (μ : Measure (S12.PrimaryInput × MosaicMarks)) [SFinite μ] : NullMeasurableSet (Hit c B P) μ := by
  have := entries_standard c
  exact MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (whole_measurable c hB P)

instance (c : FiniteChartCode) : Nonempty (P591.CutEntries c) := ⟨fun _ _ => freshMode, fun _ _ => S12.emptyPrimary⟩

/-- The Borel function for one list of scales. -/
theorem read_scales {c : FiniteChartCode} (hc : c.Separable) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (hg : ∀ t ∈ B, Fit t)
    {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) : ∃ f : S12.PrimaryInput × MosaicMarks → P591.CutEntries c, Measurable f ∧
      ∀ v y, Whole c B P (v, y) → y.2 = f v := by
  have := entries_standard c
  have := (whole_measurable c hB P).standardBorel
  obtain ⟨f, hf, e⟩ := P1764.blackwell (X := fun q : {q : Rec c | Whole c B P q} => q.1.1) (g := fun q => q.1.2.2)
    (measurable_fst.comp measurable_subtype_coe) (measurable_snd.snd.comp measurable_subtype_coe) (by
      rintro ⟨⟨v, y⟩, h⟩ ⟨⟨v', y'⟩, h'⟩ hab
      obtain rfl : v = v' := hab
      exact Whole.eq hc hg hP hP h h')
  exact ⟨f, hf, fun v y h => congrFun e ⟨(v, y), h⟩⟩

/-! ## One extraction -/

section one
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {p : PrimaryData Ω}

theorem kind_of (hp : IsMarked κ p) : P560.Kind p := by
  cases κ with
  | free => exact .inl hp
  | unit n => exact .inr ⟨n, hp.1⟩

theorem extraction_of (hp : IsMarked κ p) : P965.Extraction p ∧ HasMosaicLimits p := by
  cases κ with
  | free => exact ⟨Or.inl hp.1, hp.2⟩
  | unit n => exact ⟨Or.inr ⟨n, hp.1⟩, hp.2⟩

/-- Sources of new disks stay away from zero at almost every sample. -/
theorem seeds_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) :
    ∀ᵐ ω ∂p.law, ∀ a, ∃ r : ℕ, ∀ᶠ j in atTop, P560.SeedGap (p.finite j ω) a (1 / ((r : ℝ) + 1)) := by
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
  filter_upwards [X.conv, P964.keyed_ae h1 h3 X] with ω k1 k2 a
  have h0 : 0 < (p.limit ω).sources (Encodable.encode a) := (k2 a).seed.1
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt h0
  refine ⟨r, (k1.source a).eventually_const_lt hr |>.mono fun j hj d hd _ => ?_⟩
  simp only [finitePrimarySource, hd, Option.map_some, Option.getD_some] at hj
  exact hj.le

/-- **At almost every sample with its marks where the chart is stable the entries converge along a good sequence.** -/
theorem whole_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) {c : FiniteChartCode} (hc : c.Separable)
    {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, Fit t) (hB : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, z ∈ stableChartEvent p c bound →
      ∃ w, Whole c B p.scale (((p.limit z.1).tree, z.2), (fun j => p.finite j z.1, w)) := by
  have hk := kind_of hp
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂limitChartMeasure p c bound, q z.1 :=
    fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hy := P590.hyp_of h1 h3 (extraction_of hp).1 (extraction_of hp).2
  have hl := (ae_allCharts p c _).1 ((P1692.Gap3_of h1 h3 P560.Gap1_of_shared Ω p hk).2 c hc) bound
  filter_upwards [ae_restrict_of_ae (P1468.sound_ae h1 h3 hp c hB bound), up hk.basic.2.2.2.2.2.2, up (seeds_ae h1 h3 hp), hl,
    ae_restrict_of_ae hy.nice] with z a1 a2 a3 ⟨δ, d0, d1⟩ ⟨a5, a6⟩ hz
  have s := a1 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j hj => hj.2
  have a4 : ∃ r : ℕ, ∀ᶠ j in atTop, P560.LongParts c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2) (1 / ((r : ℝ) + 1)) := by
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt d0
    exact ⟨r, d1.mono fun j hj => hj.mono hr.le⟩
  have hT := hg _ s.1
  have g : Strong c p.scale (fun j => p.finite j z.1) (p.limit z.1).tree z.2 :=
    ⟨Sound.track (fun t ht => (hg t ht).1) X.scale s, hT.2.1, hT.2.2, a2, ⟨δ, d0, d1⟩, fun a =>
      let ⟨r, hr⟩ := a3 a; ⟨_, by positivity, hr⟩⟩
  obtain ⟨K, hK, hK'⟩ := entries_kept a6 a5 hR
  obtain ⟨w, hw⟩ := g.limit hc hK hK'
  exact ⟨w, s, a2, a4, a3, hw⟩

end one

/-- One Borel set of good trees for all extractions of one kind. -/
theorem good_set (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : IsMarked κ p) : ∃ B, MeasurableSet B ∧ (∀ t ∈ B, Fit t) ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := by
  obtain ⟨X, k1, -⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  obtain ⟨B, mB, hB, aB⟩ := P1468.good_set (p.law.map fun ω => (p.limit ω).tree)
  obtain ⟨D, mD, hD, aD⟩ := (kind_of hp).fine h1 h3 (P1691.Gap2_of h1 h3)
  refine ⟨B ∩ D ∩ P1694.properSet, (mB.inter mD).inter P1694.properSet_measurable,
    fun t ht => ⟨hB t ht.1.1, hD t ht.1.2, P1694.properSet_proper ht.2⟩, ?_⟩
  filter_upwards [ae_of_ae_map X.tree.aemeasurable (aB (fine_law X.tree k1)), aD, P1694.properSet_ae h1 h3 (kind_of hp)] with ω a1 a2 a3
    using ⟨⟨a1, a2⟩, a3⟩

/-- **`P599.Gap2`: the entries of the cut converge to one Borel function of tree and marks, the same for all extractions of one kind.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P599.Gap2 := by
  intro κ c hc
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (p : PrimaryData Ω), IsMarked κ p
  swap
  · exact ⟨fun _ => Classical.arbitrary _, measurable_const, fun Ω _ p hp => absurd ⟨Ω, _, p, hp⟩ hex⟩
  obtain ⟨Ω₀, _, p₀, hp₀⟩ := hex
  obtain ⟨ν, _, hν⟩ := P1468.tree_law h1 h3 κ
  obtain ⟨B, hB, hg, hB₀⟩ := good_set h1 h3 hp₀
  have hBν : ∀ᵐ t ∂ν, t ∈ B := by
    rw [← hν Ω₀ p₀ hp₀]
    exact (ae_map_iff (p := fun t => t ∈ B) (P1468.kind_ae h1 h3 hp₀).1.tree.aemeasurable hB).2 hB₀
  have := P599.Cut.markLaw_sfinite
  let I := {P : ℕ → ℝ // Tendsto P atTop atTop}
  have : Nonempty I := ⟨⟨fun j => (j : ℝ), tendsto_natCast_atTop_atTop⟩⟩
  choose f mf hf using fun P : I => read_scales hc hB hg P.2
  obtain ⟨A, hA, hAf⟩ := P1468.glue (ν.prod mosaicMarkLaw) (fun P : I => Hit c B P.1) (fun μ _ P => hit_null c hB P.1 μ) mf (by
    rintro P P' v ⟨y, hy⟩ ⟨y', hy'⟩
    rw [← hf P v y hy, ← hf P' v y' hy']
    exact Whole.eq hc hg P.2 P'.2 hy hy')
  refine ⟨A, hA, fun Ω _ p hp => ?_⟩
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have hl := hν Ω p hp
  have bt : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := ae_of_ae_map X.tree.aemeasurable (by rw [hl]; exact hBν)
  have hA' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ Hit c B p.scale →
      A ((p.limit z.1).tree, z.2) = f ⟨p.scale, X.scale⟩ ((p.limit z.1).tree, z.2) := by
    have q : MeasurePreserving (fun z : Ω × MosaicMarks => ((p.limit z.1).tree, z.2)) (p.law.prod mosaicMarkLaw) (ν.prod mosaicMarkLaw) :=
      MeasurePreserving.prod ⟨X.tree, hl⟩ (MeasurePreserving.id _)
    exact q.quasiMeasurePreserving.ae (hAf ⟨p.scale, X.scale⟩)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
  filter_upwards [whole_ae h1 h3 hp hc hg bt bound, ae_restrict_of_ae hA', ae_restrict_mem hS] with z a1 a2 hz
  obtain ⟨w, hw⟩ := a1 hz
  rw [a2 ⟨_, hw⟩, ← hf ⟨p.scale, X.scale⟩ _ _ hw]
  exact hw.lim

end CriticalFK.P1469
#print axioms CriticalFK.P1469.Gap2_of
