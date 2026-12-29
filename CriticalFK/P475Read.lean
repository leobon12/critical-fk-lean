import CriticalFK.P475Cover
import CriticalFK.P463Readout
import CriticalFK.P158Glue

/-! P475: **the readout is a.e. measurable for every law of the marked disk** (`P463.cut_ae` with general marks), and the choice of the child
by its jump label is measurable (`jump_choosy`). The charts outside of the closed disk are not read here (`P463.clB`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S05
open S07 (CriticalBranch cutReadout cutIndex jumpEnumeration branchPath CornerPath)
open S44 (critLaw)
open P463 (Smp clB clE clP)

/-- `P463.cut_ae` for a general law of the marked disk. -/
theorem cs_ae (H : S44.CritMap_exists) {Z : Type} [MeasurableSpace Z] (F : MarkedD → Geometry → Z)
    (h : ∀ (Y : Type) [MeasurableSpace Y] (R : Smp Y), R.Full 2 → Measurable fun y => F (R.D y) (R.G y)) {ν : Measure MarkedD} [IsFiniteMeasure ν]
    (hν : ∀ᵐ d ∂ν, P112.Marks d) : AEMeasurable (fun p : Cs => F p.1 p.2) (ν.prod critLaw) := by
  have := S44.critLaw_prob
  have hae : ∀ᵐ p ∂ν.prod critLaw, P112.Marks p.1 ∧ P106.Gen p.2 ∧ Continuous p.2.force ∧ P106.Uq p.2 := by
    have a1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := critLaw)).ae hν
    have a2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := critLaw)).ae ((S44.critLaw_fine H).and S44.critLaw_steady)
    filter_upwards [a1, a2] with p h1 h2
    refine ⟨h1, h2.1.gen, h2.2.2, fun n m hn hm _ he => ?_⟩
    exact h2.1.uniq n m _ _ _ (P106.exc_iff.2 ⟨hn, rfl, rfl⟩) (P106.exc_iff.2 ⟨hm, rfl, he.symm⟩)
  obtain ⟨S, h0, mS, hS⟩ := hae.exists_measurable_mem
  have := P463.finite_sub (μ := ν.prod critLaw) mS
  let R : Smp S := ⟨fun p => p.1.1, fun p => p.1.2, measurable_fst.comp measurable_subtype_coe, measurable_snd.comp measurable_subtype_coe,
    fun p => (hS p p.2).1, fun p => (hS p p.2).2.1⟩
  exact P463.ae_from mS h0 (R.readout_ae 2 F h (fun p => (hS p p.2).2.2.1) (fun p => (hS p p.2).2.2.2) _)

/-- The clipped readout. -/
theorem clB_ae (H : S44.CritMap_exists) {ν : Measure MarkedD} [IsFiniteMeasure ν] (hν : ∀ᵐ d ∂ν, P112.Marks d) :
    AEMeasurable (fun p => clB (cutReadout 2 p)) (ν.prod critLaw) := by
  have := S44.critLaw_prob
  have h1 : AEMeasurable (fun p : Cs => clE (pinchRun 2 p.1 p.2)) (ν.prod critLaw) :=
    cs_ae H (fun d g => clE (pinchRun 2 d g)) (fun Y _ R h => h.run) hν
  have h2 : Measurable fun q : Component S05.D × S05.E => (⟨q.1, q.2⟩ : CriticalBranch) := measurable_comap_iff.2 measurable_id
  exact h2.comp_aemeasurable ((P463.parent_meas.comp measurable_fst).aemeasurable.prodMk h1)

/-! ## The number of a cut with a given label -/

/-- Time and side of a child. -/
def tsd (o : Option (PinchDisk S05.D)) : ℝ≥0 × Bool × Bool := o.elim (0, false, false) fun ch => (ch.time, ch.side, true)

theorem meas_tsd : Measurable tsd :=
  P158.opt_meas (P158.meas_pinch.snd.fst.prodMk (P158.meas_pinch.snd.snd.fst.prodMk measurable_const))

/-- The child number `n` belongs to the jump with the label `k`. -/
def Fit (k n : ℕ) (b : CriticalBranch) : Prop := (P142.code (jumpEnumeration (branchPath b) k)).1 = 1 ∧
  tsd (b.exploration.offspring n) = ((P142.code (jumpEnumeration (branchPath b) k)).2.1, S07.toBool (P142.code (jumpEnumeration (branchPath b) k)).2.2, true)

theorem meas_Fit (k n : ℕ) : MeasurableSet {b | Fit k n b} := by
  have h2 := (P156.measurable_code k).comp (S07.measurable_branchPath (D := S05.D))
  have h3 : Measurable S07.toBool := measurable_from_top
  have h4 : Measurable fun b : CriticalBranch => tsd (b.exploration.offspring n) := meas_tsd.comp (P158.meas_off n)
  exact (h2.fst (measurableSet_singleton 1)).inter
    (measurableSet_eq_fun h4 (h2.snd.fst.prodMk ((h3.comp h2.snd.snd).prodMk measurable_const)))

theorem fit_iff {k n : ℕ} {b : CriticalBranch} : Fit k n b ↔ ∃ j, jumpEnumeration (branchPath b) k = some j ∧
    ∃ ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = S07.toBool j.2 := by
  unfold Fit tsd P142.code
  cases h1 : jumpEnumeration (branchPath b) k with
  | none => simp
  | some j =>
    cases h2 : b.exploration.offspring n with
    | none => simp
    | some ch => simp

theorem cutIndex_iff {k n : ℕ} {b : CriticalBranch} : cutIndex b k = some n ↔ Fit k n b ∧ ∀ m < n, ¬ Fit k m b := by
  simp only [fit_iff]
  unfold S07.cutIndex
  cases h1 : jumpEnumeration (branchPath b) k with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, exists_eq_left']
    split_ifs with h
    · rw [Option.some.injEq, Nat.find_eq_iff]
    · simp only [false_iff]
      exact fun h2 => h ⟨n, h2.1⟩

theorem meas_cutIndex (k n : ℕ) : MeasurableSet {b | cutIndex b k = some n} := by
  have e : {b | cutIndex b k = some n} = {b | Fit k n b} ∩ ⋂ m, ⋂ _ : m < n, {b | Fit k m b}ᶜ := by
    ext b
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact cutIndex_iff
  rw [e]
  exact (meas_Fit k n).inter (.iInter fun m => .iInter fun _ => (meas_Fit k m).compl)

theorem tsd_clip (b : CriticalBranch) (n : ℕ) : tsd ((clB b).exploration.offspring n) = tsd (b.exploration.offspring n) := by
  show tsd ((b.exploration.offspring n).map clP) = _
  cases b.exploration.offspring n <;> rfl

theorem cutIndex_clip (b : CriticalBranch) (k n : ℕ) : cutIndex (clB b) k = some n ↔ cutIndex b k = some n := by
  have h : ∀ m, Fit k m (clB b) ↔ Fit k m b := fun m => by
    unfold Fit; rw [tsd_clip]; rfl
  rw [cutIndex_iff, cutIndex_iff]
  simp only [h]

theorem index_null (H : S44.CritMap_exists) {ν : Measure MarkedD} [IsFiniteMeasure ν] (hν : ∀ᵐ d ∂ν, P112.Marks d) (k n : ℕ) :
    NullMeasurableSet {p : Cs | cutIndex (cutReadout 2 p) k = some n} (ν.prod critLaw) := by
  have h := (clB_ae H hν).nullMeasurableSet_preimage (meas_cutIndex k n)
  convert h using 1
  ext p
  exact (cutIndex_clip _ _ _).symm

theorem index_child {b : CriticalBranch} {k n : ℕ} (h : cutIndex b k = some n) : ∃ ch, S11.jumpChild b k = some ch ∧ b.exploration.offspring n = some ch := by
  obtain ⟨j, -, ch, h1, -⟩ := fit_iff.1 (cutIndex_iff.1 h).1
  exact ⟨ch, by unfold S11.jumpChild; rw [h, Option.bind_some, h1], h1⟩

/-- **The children by their jump labels** are a measurable choice. -/
theorem jump_choosy (H : S44.CritMap_exists) : Choosy S11.jumpChild := by
  intro ρ _ hρ μ _ hn k
  have hm := mkd_marks (hn.ok hρ)
  choose B0 h1 h2 h3 using fun n => (index_null H hm k n).exists_measurable_subset_ae_eq
  refine ⟨B0, h2, fun n n' h => ?_, ?_⟩
  · refine disjoint_left.2 fun p hp hp' => h ?_
    have a : cutIndex (cutReadout 2 p) k = some n := h1 n hp
    have b : cutIndex (cutReadout 2 p) k = some n' := h1 n' hp'
    exact Option.some.inj (a.symm.trans b)
  · filter_upwards [ae_all_iff.2 h3] with p hp
    refine ⟨fun n h => index_child (h1 n h), fun h => ?_⟩
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨n, hi, -⟩ := Option.bind_eq_some_iff.1 hc
    exact ⟨n, (hp n).symm.mp hi⟩

end CriticalFK.P475
