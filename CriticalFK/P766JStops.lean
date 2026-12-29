import CriticalFK.P766JOutline
import CriticalFK.P470Stop

/-! Copy of `P470Stops` for the path `jumpReadout` (P766).
P470: stopping times of the lengths as functions of the path, and the statements `S44.Q14_times`, `S44.Q14_pass` for one split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open F04 (positiveQuadrant)

/-- An exploration with prescribed lengths. -/
def eOf (v : LengthPath) : E := ⟨emptyGeometry, v, 0, fun _ => none, fun _ => none⟩

theorem past_mem {t : ℝ≥0} {A : Set E} (h : MeasurableSet[lengthPast t] A) :
    ∃ S : Set (ℝ≥0 → Split), MeasurableSet S ∧ ∀ e : E, e ∈ A ↔ stoppedPath e.lengths t ∈ S := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S, hS, fun _ => Iff.rfl⟩

theorem stopped_agree {r : ℝ≥0} {v v' : LengthPath} (h : Agree r v v') : stoppedPath v r = stoppedPath v' r :=
  funext fun s => h _ (min_le_right s r)

/-- A stopping time of the lengths is seen by the path up to any later time. -/
theorem stop_local {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {e e' : E} {r : ℝ≥0} (h : τ e < r) (k : Agree r e.lengths e'.lengths) : τ e' = τ e := by
  have key : ∀ t < r, (τ e ≤ t ↔ τ e' ≤ t) := fun t ht => by
    have h1 : MeasurableSet[lengthPast r] {e : E | τ e ≤ t} := MeasurableSpace.measurableSet_iInf.1 (hτ t) ⟨r, ht⟩
    obtain ⟨S, -, hS⟩ := past_mem h1
    have h2 := hS e
    have h3 := hS e'
    rw [stopped_agree k] at h2
    exact h2.trans h3.symm
  have h1 := (key _ h).1 le_rfl
  exact le_antisymm h1 ((key _ (h1.trans_lt h)).2 le_rfl)

theorem stop_same {τ : E → ℝ≥0} (hτ : IsLengthStop τ) (e : E) : τ (eOf e.lengths) = τ e :=
  stop_local hτ (lt_add_of_pos_right _ one_pos) fun _ _ => rfl

theorem measurable_stopped (r : ℝ≥0) : Measurable fun v : LengthPath => stoppedPath v r :=
  Measurable.of_eval fun _ => P104.measurable_eval measurable_id measurable_const

theorem stop_meas {τ : E → ℝ≥0} (hτ : IsLengthStop τ) : Measurable fun v : LengthPath => τ (eOf v) := by
  refine measurable_of_Iic fun t => ?_
  have h1 : MeasurableSet[lengthPast (t + 1)] {e : E | τ e ≤ t} := MeasurableSpace.measurableSet_iInf.1 (hτ t) ⟨t + 1, lt_add_of_pos_right _ one_pos⟩
  obtain ⟨S, hS, h2⟩ := past_mem h1
  have e : (fun v : LengthPath => τ (eOf v)) ⁻¹' Iic t = (fun v : LengthPath => stoppedPath v (t + 1)) ⁻¹' S := by
    ext v; exact h2 (eOf v)
  rw [e]; exact measurable_stopped _ hS

theorem stop_stable {τ : E → ℝ≥0} (hτ : IsLengthStop τ) : StableO fun v => (τ (eOf v) : ℝ≥0∞) := fun v v' t r h1 h2 h3 => by
  have e1 : τ (eOf v) = t := ENNReal.coe_injective h1
  show (τ (eOf v') : ℝ≥0∞) = t
  rw [stop_local hτ (e := eOf v) (e' := eOf v') (by rw [e1]; exact h2) h3, e1]

theorem on_mono {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {μ : Measure Ω} {X : Ω → E} {τ : E → ℝ≥0} {p q : MeasurableSpace E} (h : p ≤ q)
    (H : MarkedFactorizationOn γ μ X τ q) : MarkedFactorizationOn γ μ X τ p :=
  fun n pick hp hi F a1 a2 a3 G b1 b2 b3 A hA hj => H n pick (hp.mono h le_rfl) hi F a1 a2 a3 G b1 b2 b3 A (h _ hA) hj

theorem const_stop (t : ℝ≥0) : IsLengthStop fun _ : E => t := fun s => by
  by_cases h : t ≤ s
  · rw [show {e : E | t ≤ s} = univ from eq_univ_of_forall fun _ => h]; exact @MeasurableSet.univ _ (lengthRightPast s)
  · rw [show {e : E | t ≤ s} = ∅ from eq_empty_of_forall_notMem fun _ k => h k]; exact @MeasurableSet.empty _ (lengthRightPast s)

theorem past_le (t : ℝ≥0) : (lengthPast t : MeasurableSpace E) ≤ lengthStopPast fun _ => t := by
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨Prod.snd ⁻¹' S, measurable_snd hS, rfl⟩

/-! ### Passages -/

/-- The first passage below the level `u`; `⊤` if there is none. -/
def pT (a : Bool) (u : ℝ) (v : LengthPath) : ℝ≥0∞ := ⨅ s ∈ {t : ℝ≥0 | sideValue (v.val t) a < u}, (s : ℝ≥0∞)

theorem pT_lt {a : Bool} {u : ℝ} {v : LengthPath} {q : ℝ≥0∞} : pT a u v < q ↔ ∃ s : ℝ≥0, sideValue (v.val s) a < u ∧ (s : ℝ≥0∞) < q := by
  unfold pT; simp only [iInf_lt_iff, mem_ofPred_eq, exists_prop]

theorem pT_meas (a : Bool) (u : ℝ) : Measurable (pT a u) := by
  refine measurable_of_Iio fun q => ?_
  have e : pT a u ⁻¹' Iio q = ⋃ n : ℕ, {v | (rationalTime n : ℝ≥0∞) < q ∧ sideValue (v.val (rationalTime n)) a < u} := by
    ext v
    simp only [mem_iUnion, mem_preimage, mem_Iio, mem_ofPred_eq]
    rw [pT_lt]
    constructor
    · rintro ⟨s, h1, h2⟩
      obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
      obtain ⟨n, h5, h6⟩ := (pass_rat v a u r).1 ⟨s, ENNReal.coe_lt_coe.1 h3, h1⟩
      exact ⟨n, (ENNReal.coe_lt_coe.2 h5).trans h4, h6⟩
    · rintro ⟨n, h1, h2⟩; exact ⟨_, h2, h1⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter ?_
  exact measurableSet_lt ((measurable_side a).comp (P104.measurable_eval measurable_id measurable_const)) measurable_const

theorem pT_stable (a : Bool) (u : ℝ) : StableO (pT a u) := by
  have key : ∀ (v v' : LengthPath) (r : ℝ≥0), pT a u v < r → Agree r v v' → pT a u v' ≤ pT a u v := fun v v' r h k => by
    refine le_of_forall_gt fun q hq => ?_
    obtain ⟨s, h1, h2⟩ := pT_lt.1 (lt_min hq h)
    refine pT_lt.2 ⟨s, ?_, h2.trans_le (min_le_left _ _)⟩
    rw [← k s (ENNReal.coe_le_coe.1 (h2.trans_le (min_le_right _ _)).le)]; exact h1
  intro v v' t r h1 h2 h3
  have h4 : pT a u v < r := by rw [h1]; exact ENNReal.coe_lt_coe.2 h2
  have h5 := key v v' r h4 h3
  rw [← h1]
  exact le_antisymm h5 (key v' v r (h5.trans_lt h4) h3.symm)

theorem pT_eq {a : Bool} {u : ℝ} {e : E} (h : ∃ s : ℝ≥0, sideValue (e.lengths.val s) a < u) : pT a u e.lengths = passTime a u e := by
  unfold pT passTime
  exact (ENNReal.coe_sInf (s := {t | sideValue (e.lengths.val t) a < u}) h).symm

/-! ### One split -/

/-- **The transfer**: from the law at a time of the path to the factorization on the space of the marked disks and explorations. -/
def RawAt (z : ℝ × ℝ) (T : LengthPath → ℝ≥0∞) : Prop := ∀ᵐ w ∂sL z, ∀ t : ℝ≥0, T (Ln w) = t → Survives (ex w) t → remSplit (ex w) t = (Ln w).val t

/-- The transfer from the law at a time of the path to the marked factorization on the law of the cuts. -/
def Transfer : Prop := ∀ (_ : Hyp) (z : ℝ × ℝ), Typ z → ∀ (τ : E → ℝ≥0) (T : LengthPath → ℝ≥0∞), Measurable T → StableO T →
  (∀ᵐ w ∂sL z, T (Ln w) = τ (ex w)) → UptoLaw z T → RawAt z T →
  MarkedFactorizationOn 2 (S44.cutLaw z) (fun p => (cutReadout 2 p).exploration) τ (lengthStopPast τ)

theorem past_law (H : Hyp) (g : Transfer) {z : ℝ × ℝ} (T : Typ z) (hA : ∀ T : LengthPath → ℝ≥0∞, Measurable T → StableO T → UptoLaw z T ∧ RawAt z T) :
    MarkedPastLaw (S44.cutLaw z) (cutReadout 2) := by
  have key : ∀ τ : E → ℝ≥0, IsLengthStop τ → MarkedFactorizationOn 2 (S44.cutLaw z) (fun p => (cutReadout 2 p).exploration) τ (lengthStopPast τ) := fun τ hτ => by
    have h1 := (stop_meas hτ).coe_nnreal_ennreal
    exact g H z T τ (fun v => (τ (eOf v) : ℝ≥0∞)) h1 (stop_stable hτ) (ae_of_all _ fun w => by rw [stop_same hτ]) (hA _ h1 (stop_stable hτ)).1 (hA _ h1 (stop_stable hτ)).2
  exact ⟨fun t => on_mono (past_le t) (key _ (const_stop t)), fun τ hτ _ => key τ hτ⟩

theorem pass_law (H : Hyp) (g : Transfer) {z : ℝ × ℝ} (T : Typ z) (hA : ∀ T : LengthPath → ℝ≥0∞, Measurable T → StableO T → UptoLaw z T ∧ RawAt z T) (a : Bool)
    {u : ℝ} (hu : 0 < u) : MarkedFactorizationOn 2 (S44.cutLaw z) (fun p => (cutReadout 2 p).exploration) (passTime a u) (lengthStopPast (passTime a u)) := by
  refine g H z T _ (pT a u) (pT_meas a u) (pT_stable a u) ?_ (hA _ (pT_meas a u) (pT_stable a u)).1 (hA _ (pT_meas a u) (pT_stable a u)).2
  filter_upwards [H.ae_smp T] with w S
  refine pT_eq ?_
  have h1 := S.pok.reg
  refine ⟨(branchPath (bR w)).1.toNNReal, ?_⟩
  have h2 := h1.2.2.2.2.2.1 (branchPath (bR w)).1.toNNReal (by rw [ENNReal.coe_toNNReal h1.2.1.ne])
  change (ex w).lengths.val _ = 0 at h2
  rw [h2]; cases a <;> exact hu

end CriticalFK.P766.J
