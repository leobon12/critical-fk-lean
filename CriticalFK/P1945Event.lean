import CriticalFK.P1945Meas
import CriticalFK.P1628

/-! P1945, part 6: **charts and numbers are random variables**: `chart_eq`, the callers of the signed field (`callers_meas`), the events "A is a birth and the
cell of the caller n" (`cell_null`), and with them `pick`, `number` and the root caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open S44 (levelLaw)
open P1854 P650 P1940
open P908 (Coord toCoord)
open K13 (depth)

/-! ### General -/

theorem glue {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι] {μ : Measure X} {f : X → Y} {E : ι → Set X}
    (hE : ∀ i, NullMeasurableSet (E i) μ) (cov : ∀ᵐ x ∂μ, ∃ i, x ∈ E i) {g : ι → X → Y} (hg : ∀ i, AEMeasurable (g i) μ)
    (e : ∀ i, ∀ᵐ x ∂μ, x ∈ E i → f x = g i x) : AEMeasurable f μ := by
  have h1 : AEMeasurable f (μ.restrict (⋃ i, E i)) := by
    refine aemeasurable_iUnion_iff.2 fun i => ((hg i).restrict).congr ?_
    exact ((ae_restrict_iff'₀ (hE i)).2 (e i)).mono fun x hx => hx.symm
  rwa [Measure.restrict_eq_self_of_ae_mem (cov.mono fun x hx => mem_iUnion.2 hx)] at h1

theorem eq_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} {f g : X → Y} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : NullMeasurableSet {x | f x = g x} μ :=
  (hf.prodMk hg).nullMeasurableSet_preimage (s := {q : Y × Y | q.1 = q.2}) (measurableSet_eq_fun measurable_fst measurable_snd)

/-! ### The chart at an address -/

variable {Λ : Measure Scene}

/-- The chart, read from frame and state. -/
def chartOf (b : Bool) (x : Shown) : S11.QuantumChart :=
  ⟨S08.scaleDisk ((x.1.1 * x.2.2.1.2.1) ^ 2) x.2.1.1.1, back fun i => (⟨(0,0,0),x.1.2.2 b⟩ : S11.QuantumChart).embed (x.2.1.2 i)⟩

theorem chartOf_meas (b : Bool) : Measurable (chartOf b) := by
  refine chart_meas (P494.measurable_scaleDisk.comp (((measurable_fst.fst.mul measurable_snd.snd.fst.snd.fst).pow_const 2).prodMk measurable_snd.fst.fst.fst))
    (back_meas.comp (measurable_pi_iff.2 fun i => ?_))
  exact P227.measurable_chart_embed.comp ((chart_meas measurable_const ((measurable_pi_apply b).comp measurable_fst.snd.snd)).prodMk
    ((measurable_pi_apply i).comp measurable_snd.fst.snd))

theorem emb_cont {S : Scene} {τ : Tapes} {A : Adr} (h : ContinuousOn (giftAt S τ A).view (Metric.closedBall 0 1)) :
    Continuous fun z : S07.ClosedDisk => emb S τ A z :=
  (S.side A.1).continuous.comp (P227.continuous_closedRetraction.comp (continuousOn_iff_continuous_domRestrict.1 h))

theorem chart_of_cont {S : Scene} {τ : Tapes} {A : Adr} (h : ContinuousOn (giftAt S τ A).view (Metric.closedBall 0 1)) :
    P1854.chartAt S τ A = chartOf A.1 (shownAt A (S,τ)) := by
  unfold P1854.chartAt
  rw [toMap_back (emb_cont h)]
  rfl

section
variable (h : IsScene Λ) (K : Known) (A : Adr)
include h K

theorem view_cont : ∀ᵐ p ∂Λ.prod tapesLaw, ContinuousOn (giftAt p.1 p.2 A).view (Metric.closedBall 0 1) :=
  (seed_pres h A.1).quasiMeasurePreserving.ae (all_ae K A.2).1.cont

theorem chart_eq : ∀ᵐ p ∂Λ.prod tapesLaw, P1854.chartAt p.1 p.2 A = chartOf A.1 (shownAt A p) :=
  (view_cont h K A).mono fun _ hp => chart_of_cont hp

theorem chartAt_meas : AEMeasurable (fun p : Scene × Tapes => P1854.chartAt p.1 p.2 A) (Λ.prod tapesLaw) :=
  ((chartOf_meas A.1).comp_aemeasurable (shown_meas h K A)).congr ((chart_eq h K A).mono fun _ hp => hp.symm)

theorem born_null : NullMeasurableSet {p : Scene × Tapes | BornAt p.1 p.2 A} (Λ.prod tapesLaw) :=
  (shown_meas h K A).nullMeasurableSet_preimage (s := {x : Shown | x.2.2.1.1.1 = A.2}) (measurable_snd.snd.fst.fst.fst (measurableSet_singleton A.2))

theorem plus_null : NullMeasurableSet {p : Scene × Tapes | (giftAt p.1 p.2 A).plus = true} (Λ.prod tapesLaw) :=
  (shown_meas h K A).nullMeasurableSet_preimage (s := {x : Shown | x.2.2.1.2.2 = true}) (measurable_snd.snd.fst.snd.snd (measurableSet_singleton true))

theorem region_meas : AEMeasurable (fun p : Scene × Tapes => region (P1854.chartAt p.1 p.2 A)) (Λ.prod tapesLaw) := by
  have := h.prob
  have : IsProbabilityMeasure ((Λ.prod tapesLaw).map fun p => P1854.chartAt p.1 p.2 A) := (Measure.isProbabilityMeasure_map_iff (chartAt_meas h K A)).2 inferInstance
  exact (region_ae _).comp_aemeasurable (chartAt_meas h K A)
end

/-! ### The callers of the signed field -/

/-- The callers without charts, as a base of S11. -/
def bb (S : Scene) : S11.ComparisonBase := (K13.alone S.bare).1

theorem bb_meas : Measurable bb := by
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have h2 : Measurable fun S : Scene => ((S.field,S.real,S.wall,fun _ => ⟨(0,0,0),ContinuousMap.const _ pole⟩) : K13.Base) :=
    field_meas.prodMk (real_meas.prodMk (wall_meas.prodMk measurable_const))
  exact h1.comp h2

/-- What is measurable of the callers. -/
structure Readers (Λ : Measure Scene) (M : ℕ → Set Scene) (D : ℕ → Scene → Window) (m : ℕ → Scene → ℝ) : Prop where
  met : ∀ n, MeasurableSet (M n)
  dom : ∀ n, Measurable (D n)
  mean : ∀ n, Measurable (m n)
  spec : ∀ᵐ S ∂Λ, ∀ n, (K13.Met S.bare n ↔ S ∈ M n) ∧ (K13.Met S.bare n → (K13.caller S.bare n).node.domain = D n S ∧ (K13.caller S.bare n).node.mean = m n S)

theorem callers_meas (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h : IsScene Λ) : ∃ M D m, Readers Λ M D m := by
  have hh := h6.2.1
  have hs : P223.CallerFamilyMeasurable := P201.U6_1a_new.1.2
  obtain ⟨L, hL, aL⟩ := P223.exists_liftFamily h6.1 hh (P1628.U6_1f_measurability_of h6.1)
  refine ⟨fun n => {S | P223.Prs depth L (bb S) (0,n) ∧ P223.kd (0,n) ≠ 1}, fun n S => (P223.rd depth L (bb S) (0,n)).node.domain,
    fun n S => (P223.rd depth L (bb S) (0,n)).node.mean, ⟨fun n => ?_, fun n => (P223.meas_dom hs hh hL (0,n)).comp bb_meas,
    fun n => (P223.meas_mean hs hh hL (0,n)).comp bb_meas, ?_⟩⟩
  · exact (bb_meas (P223.meas_prs hs hh hL (0,n))).inter (MeasurableSet.const _)
  · filter_upwards [scene_field hC h6 h (P223.ae_goodJ P201.U6_1a_new h6.1 hh), scene_field hC h6 h aL] with S a b n
    have g : P223.GoodB L (bb S) := ⟨fun _ => a, fun _ => b⟩
    have e1 : S11.Present depth (bb S) 0 n ↔ P223.Prs depth L (bb S) (0,n) := P223.present_iff g (0,n)
    have e0 : (S11.slotCaller depth (bb S) 0 n).kind = P223.kd (0,n) := rfl
    have e4 : K13.Met S.bare n ↔ S11.Present depth (bb S) 0 n ∧ (S11.slotCaller depth (bb S) 0 n).kind ≠ 1 := Iff.rfl
    refine ⟨by rw [e4, e1, e0], fun hn => ?_⟩
    have e2 : S11.slotCaller depth (bb S) 0 n = P223.rd depth L (bb S) (0,n) := by
      have c : P223.Cn depth L (bb S) (0,n) := (e1.1 (e4.1 hn).1).1
      exact P223.slot_eq (i := (0,n)) g c
    have e3 : K13.caller S.bare n = P223.rd depth L (bb S) (0,n) := e2
    rw [e3]; exact ⟨rfl, rfl⟩

/-! ### Fields of the disks -/

theorem shift_free (c : ℝ) : (levelLaw 0).map (fun k => shift k c) = levelLaw c := by
  ext s hs
  have m : Measurable fun k : Fld dWin => shift k c := Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply m hs]
  exact (P205.gffLaw_const (P202.admissible_of_dirichlet S10.round_isDirichletDomain) c hs).symm

theorem read_ae (h : IsScene Λ) (K : Known) : ∀ᵐ p ∂Λ.prod tapesLaw, ReadOK p.1 p.2 := by
  have H : ∀ A : Adr, MeasurePreserving (seedAt A.1) (Λ.prod tapesLaw) seedLaw := fun A => seed_pres h A.1
  have L : ∀ a, seedLaw.map (P1940.field a) = levelLaw 0 := fun a => by
    have C := (all_ae K a).1
    have := C.prob
    have e := congrArg (Measure.map Prod.snd) C.ind
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (C.ms.prodMk C.mf), Measure.map_snd_prod, measure_univ, one_smul] at e
    exact e
  have T : ∀ {q : Fld dWin → Prop}, (∀ᵐ k ∂levelLaw 0, q k) → ∀ᵐ p ∂Λ.prod tapesLaw, ∀ A, q (giftAt p.1 p.2 A).field := fun {q} hq =>
    ae_all_iff.2 fun A => (H A).quasiMeasurePreserving.ae (ae_of_ae_map (all_ae K A.2).1.mf (by rw [L]; exact hq))
  have h2 : ∀ᵐ k ∂levelLaw 0, ∀ z : ℤ, shift k (z * S10.heightGap) ≠ junk := by
    refine ae_all_iff.2 fun z => ?_
    obtain ⟨s, ms, js, hs⟩ := P231.exists_atom_cover junk
    have m : Measurable fun k : Fld dWin => shift k (z * S10.heightGap) := Lib.N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    have h3 : ∀ᵐ k ∂levelLaw (z * S10.heightGap), k ∉ s := measure_eq_zero_iff_ae_notMem.1 (hs _)
    rw [← shift_free] at h3
    exact (ae_of_ae_map m.aemeasurable h3).mono fun k hk e => hk (by rw [e]; exact js)
  filter_upwards [T P231.ae_tr, T h2] with p a b
  exact ⟨a, b⟩

/-! ### What holds for almost every sample -/

structure Good (S : Scene) (τ : Tapes) : Prop where
  field : FieldOK S.field
  read : ReadOK S τ
  callers : CallersAt S τ

theorem good_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h : IsScene Λ) (K : Known) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    ∀ᵐ p ∂Λ.prod tapesLaw, Good p.1 p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fieldOK_ae hC h6 h), read_ae h K, hA] with p a b c
  exact ⟨a, b, c⟩

/-- **The event of a cell.** -/
theorem cell_iff {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ} (g : Good S τ) (hb : BornAt S τ A) :
    Cell S τ A n ↔ K13.Met S.bare n ∧ region (P1854.chartAt S τ A) = (K13.caller S.bare n).node.domain := by
  constructor
  · intro h
    exact ⟨h.bare, region_eq (P231.fits_slot (cell_valid h))⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := g.callers.named A hb
    obtain ⟨B, -, hB⟩ := g.callers.onto n h1
    refine cell_of_domain g.field g.read hm.toCell h1 hB ?_
    rw [← h2]
    exact region_eq (P231.fits_slot (cell_valid hm.toCell))

/-- Everything which is used for the events. -/
structure Setting (Λ : Measure Scene) (M : ℕ → Set Scene) (D : ℕ → Scene → Window) (m : ℕ → Scene → ℝ) : Prop where
  scene : IsScene Λ
  known : Known
  readers : Readers Λ M D m
  good : ∀ᵐ p ∂Λ.prod tapesLaw, Good p.1 p.2

section
variable {M : ℕ → Set Scene} {D : ℕ → Scene → Window} {m : ℕ → Scene → ℝ} (H : Setting Λ M D m)
include H

theorem Setting.spec : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, (K13.Met p.1.bare n ↔ p.1 ∈ M n) ∧
    (K13.Met p.1.bare n → (K13.caller p.1.bare n).node.domain = D n p.1 ∧ (K13.caller p.1.bare n).node.mean = m n p.1) :=
  Measure.quasiMeasurePreserving_fst.ae H.readers.spec

theorem cell_null (A : Adr) (n : ℕ) : NullMeasurableSet {p : Scene × Tapes | BornAt p.1 p.2 A ∧ Cell p.1 p.2 A n} (Λ.prod tapesLaw) := by
  have := P223.window_standardBorel
  have h1 : NullMeasurableSet {p : Scene × Tapes | p.1 ∈ M n} (Λ.prod tapesLaw) := (measurable_fst (H.readers.met n)).nullMeasurableSet
  have h2 : NullMeasurableSet {p : Scene × Tapes | region (P1854.chartAt p.1 p.2 A) = D n p.1} (Λ.prod tapesLaw) :=
    eq_null (region_meas H.scene H.known A) ((H.readers.dom n).comp measurable_fst).aemeasurable
  refine ((born_null H.scene H.known A).inter (h1.inter h2)).congr ?_
  filter_upwards [H.good, H.spec] with p g s
  refine propext (and_congr_right fun hb => Iff.symm ((cell_iff g hb).trans ?_))
  constructor
  · rintro ⟨a, b⟩; exact ⟨(s n).1.1 a, b.trans ((s n).2 a).1⟩
  · rintro ⟨a, b⟩; exact ⟨(s n).1.2 a, b.trans ((s n).2 ((s n).1.2 a)).1.symm⟩

theorem named_null (A : Adr) (n : ℕ) : NullMeasurableSet {p : Scene × Tapes | BornAt p.1 p.2 A ∧ Named p.1 p.2 A n} (Λ.prod tapesLaw) := by
  have := P223.window_standardBorel
  let c : ℕ → Prop := fun k => P223.kd (0,k) = 0
  have hk : ∀ (S : Scene) k, (K13.caller S.bare k).kind = P223.kd (0,k) := fun _ _ => rfl
  let Q : ℕ → Set (Scene × Tapes) := fun k => {p | c k ↔ (giftAt p.1 p.2 A).plus = true}
  have hQ : ∀ k, NullMeasurableSet (Q k) (Λ.prod tapesLaw) := fun k => by
    by_cases hc : c k
    · exact (plus_null H.scene H.known A).congr (.of_forall fun p => propext ⟨fun h => ⟨fun _ => h, fun _ => hc⟩, fun h => h.1 hc⟩)
    · exact (plus_null H.scene H.known A).compl.congr (.of_forall fun p => propext ⟨fun h => ⟨fun h' => absurd h' hc, fun h' => absurd h' h⟩, fun h h' => hc (h.2 h')⟩)
  let R : ℕ → Set (Scene × Tapes) := fun k => ({p | p.1 ∈ M k} ∩ (Q k ∩ {p | D k p.1 = D n p.1}))ᶜ
  have hR : ∀ k, NullMeasurableSet (R k) (Λ.prod tapesLaw) := fun k =>
    ((measurable_fst (H.readers.met k)).nullMeasurableSet.inter ((hQ k).inter
      (eq_null ((H.readers.dom k).comp measurable_fst).aemeasurable ((H.readers.dom n).comp measurable_fst).aemeasurable))).compl
  refine ((cell_null H A n).inter ((hQ n).inter (NullMeasurableSet.iInter fun k => NullMeasurableSet.iInter fun _ : k < n => hR k))).congr ?_
  filter_upwards [H.spec] with p s
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h2, by rw [hk]; exact h3, fun k hkn hm hp he => ?_⟩
    have h5 := mem_iInter₂.1 h4 k hkn
    refine h5 ⟨(s k).1.1 hm, by rw [hk] at hp; exact hp, ?_⟩
    show D k p.1 = D n p.1
    rw [← ((s k).2 hm).1, ← ((s n).2 h2.bare).1]
    exact SetLike.coe_injective he
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2.toCell⟩, by have := h2.kind; rw [hk] at this; exact this, mem_iInter₂.2 fun k hkn => ?_⟩
    rintro ⟨a, b, d⟩
    have hm := (s k).1.2 a
    refine h2.least k hkn hm (by rw [hk]; exact b) ?_
    rw [((s k).2 hm).1, ((s n).2 h2.toCell.bare).1]
    exact congrArg points d

/-! ### Numbers, charts, root -/

omit H in
theorem number_iff {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ} : some n = number S τ A ↔ BornAt S τ A ∧ Named S τ A n := by
  constructor
  · intro h
    by_cases g : BornAt S τ A ∧ ∃ n, Named S τ A n
    · obtain ⟨k, hk⟩ := g.2
      obtain ⟨j, hj, gj⟩ := number_some g.1 hk
      rw [hj] at h
      rw [Option.some_injective _ h]; exact ⟨g.1, gj⟩
    · have : number S τ A = none := dite_eq_right g
      rw [this] at h; exact absurd h (Option.some_ne_none n)
  · rintro ⟨h1, h2⟩; exact (number_named h1 h2).symm

theorem numbers_meas (A : Adr) : AEMeasurable (fun p : Scene × Tapes => number p.1 p.2 A) (Λ.prod tapesLaw) := by
  have h1 : ∀ n, NullMeasurableSet {p : Scene × Tapes | some n = number p.1 p.2 A} (Λ.prod tapesLaw) := fun n =>
    (named_null H A n).congr (.of_forall fun p => propext number_iff.symm)
  refine ae_of_null fun b => ?_
  cases b with
  | some n => exact h1 n
  | none =>
    refine (NullMeasurableSet.iUnion h1).compl.congr (.of_forall fun p => propext ⟨fun h => ?_, fun h => ?_⟩)
    · cases e : number p.1 p.2 A with
      | none => exact e.symm
      | some n => exact absurd (mem_iUnion.2 ⟨n, e.symm⟩) h
    · intro h'
      obtain ⟨n, hn⟩ := mem_iUnion.1 h'
      exact Option.some_ne_none n (hn.trans h.symm)

/-- The first cell of the caller n is A. -/
def isFirst (n : ℕ) (A : Adr) : Set (Scene × Tapes) :=
  {p | BornAt p.1 p.2 A ∧ Cell p.1 p.2 A n} ∩ ⋂ (B : Adr) (_ : Encodable.encode B < Encodable.encode A), {p | BornAt p.1 p.2 B ∧ Cell p.1 p.2 B n}ᶜ

omit H in
theorem first_iff {S : Scene} {τ : Tapes} {n : ℕ} {A : Adr} : firstCell S τ n = some A ↔ (S,τ) ∈ isFirst n A := by
  constructor
  · intro h
    by_cases g : ∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n
    · have h2 : firstCell S τ n = some (Nat.find_spec g).choose := dite_eq_left g
      have h3 := (Nat.find_spec g).choose_spec
      have e : A = (Nat.find_spec g).choose := Option.some_injective _ (h.symm.trans h2)
      rw [← e] at h3
      refine ⟨h3.2, mem_iInter₂.2 fun B hB hc => ?_⟩
      exact Nat.find_min g (by rw [← h3.1]; exact hB) ⟨B, rfl, hc⟩
    · have : firstCell S τ n = none := dite_eq_right g
      rw [this] at h; exact absurd h.symm (Option.some_ne_none A)
  · rintro ⟨h1, h2⟩
    have g : ∃ k : ℕ, ∃ A : Adr, Encodable.encode A = k ∧ BornAt S τ A ∧ Cell S τ A n := ⟨_, A, rfl, h1⟩
    have h3 : firstCell S τ n = some (Nat.find_spec g).choose := dite_eq_left g
    have h4 := (Nat.find_spec g).choose_spec
    rw [h3]
    refine congrArg some (Encodable.encode_injective (le_antisymm ?_ (not_lt.1 fun hl => mem_iInter₂.1 h2 _ hl h4.2)))
    rw [h4.1]; exact Nat.find_min' g ⟨A, rfl, h1⟩

theorem first_null (n : ℕ) (A : Adr) : NullMeasurableSet {p : Scene × Tapes | firstCell p.1 p.2 n = some A} (Λ.prod tapesLaw) := by
  refine NullMeasurableSet.congr (s := isFirst n A) ?_ (.of_forall fun p => propext first_iff.symm)
  exact (cell_null H A n).inter (.iInter fun B => .iInter fun _ => (cell_null H B n).compl)

theorem first_none_null (n : ℕ) : NullMeasurableSet {p : Scene × Tapes | firstCell p.1 p.2 n = none} (Λ.prod tapesLaw) := by
  refine (NullMeasurableSet.iUnion fun A => first_null H n A).compl.congr (.of_forall fun p => propext ⟨fun h => ?_, fun h => ?_⟩)
  · cases e : firstCell p.1 p.2 n with
    | none => exact e
    | some A => exact absurd (mem_iUnion.2 ⟨A, e⟩) h
  · intro h'
    obtain ⟨A, hA⟩ := mem_iUnion.1 h'
    exact Option.some_ne_none A (hA.symm.trans h)

/-- A variable which is chosen by the first cell. -/
theorem first_glue {Y : Type} [MeasurableSpace Y] (n : ℕ) {f : Scene × Tapes → Y} {g : Adr → Scene × Tapes → Y} {g₀ : Scene × Tapes → Y}
    (hg : ∀ A, AEMeasurable (g A) (Λ.prod tapesLaw)) (hg₀ : AEMeasurable g₀ (Λ.prod tapesLaw))
    (e : ∀ A, ∀ᵐ p ∂Λ.prod tapesLaw, firstCell p.1 p.2 n = some A → f p = g A p) (e₀ : ∀ᵐ p ∂Λ.prod tapesLaw, firstCell p.1 p.2 n = none → f p = g₀ p) :
    AEMeasurable f (Λ.prod tapesLaw) := by
  refine glue (ι := Option Adr) (E := fun o => {p | firstCell p.1 p.2 n = o}) (g := fun o => o.elim g₀ g) (fun o => ?_) (.of_forall fun p => ⟨_, rfl⟩)
    (fun o => ?_) (fun o => ?_)
  · cases o with
    | none => exact first_none_null H n
    | some A => exact first_null H n A
  · cases o with
    | none => exact hg₀
    | some A => exact hg A
  · cases o with
    | none => exact e₀
    | some A => exact e A

theorem picks_meas (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => pick p.1 p.2 n) (Λ.prod tapesLaw) :=
  first_glue H n (g := fun A p => P1854.chartAt p.1 p.2 A) (g₀ := fun _ => ⟨(0,0,0),ContinuousMap.const _ pole⟩) (fun A => chartAt_meas H.scene H.known A)
    aemeasurable_const (fun A => .of_forall fun p hp => by unfold pick; rw [hp]) (.of_forall fun p hp => by unfold pick; rw [hp])

theorem base_ae : AEMeasurable (fun p : Scene × Tapes => baseOf p.1 p.2) (Λ.prod tapesLaw) :=
  (field_meas.comp measurable_fst).aemeasurable.prodMk ((real_meas.comp measurable_fst).aemeasurable.prodMk
    ((wall_meas.comp measurable_fst).aemeasurable.prodMk (aemeasurable_pi_iff.2 (picks_meas H))))

theorem root_meas : AEMeasurable (fun d : K13.Base => K13.rootCaller (K13.withBase d) true) ((Λ.prod tapesLaw).map fun p => baseOf p.1 p.2) := by
  have := H.scene.prob
  have := scene_borel
  have b1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have b2 := P227.quantum_standard
  have b3 : StandardBorelSpace K13.Base := inferInstance
  refine descend (base_ae H) ?_
  show AEMeasurable (fun p : Scene × Tapes => rootOf p.1 false) (Λ.prod tapesLaw)
  refine ae_of_null fun n => (named_null H (false,[]) n).congr ?_
  filter_upwards [H.good] with p g
  refine propext ⟨fun h => named_unique h.2 (g.callers.root false), fun h => ⟨rfl, ?_⟩⟩
  rw [show n = _ from h]; exact g.callers.root false
end

end CriticalFK.P1945
#print axioms CriticalFK.P1945.root_meas
