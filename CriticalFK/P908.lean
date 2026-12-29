import CriticalFK.P658Plan
import CriticalFK.P908Good
import CriticalFK.P908Agree
import CriticalFK.P908Couple

/-! P908: `P658.Gap2`, the stability of a limit fan in its start window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem near_start {s : Option (ℝ × ℝ)} {ws : ℕ → Option (ℝ × ℝ)} (h : ∀ n : ℕ, StartClose (1 / ((n : ℝ) + 1)) s (ws n)) :
    Near (startRim s) fun n => startRim (ws n) := by
  cases s with
  | none =>
    have e : ∀ n, ws n = none := fun n => by
      have := h n
      cases hw : ws n with
      | none => rfl
      | some q => rw [hw] at this; exact this.elim
    simp only [e]
    exact near_const _
  | some p =>
    have e : ∀ n, ∃ q, ws n = some q ∧ |p.1 - q.1| < 1 / ((n : ℝ) + 1) ∧ |p.2 - q.2| < 1 / ((n : ℝ) + 1) := fun n => by
      have := h n
      cases hw : ws n with
      | none => rw [hw] at this; exact this.elim
      | some q => rw [hw] at this; exact ⟨q, rfl, this⟩
    choose q e1 e2 e3 using e
    have key : ∀ (x : ℝ) (y : ℕ → ℝ), (∀ n, |x - y n| < 1 / ((n : ℝ) + 1)) → Tendsto y atTop (𝓝 x) := fun x y hy => by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm, Real.dist_eq]; exact (hy n).le
    simp only [e1]
    exact ⟨Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩, key _ _ e2, key _ _ e3⟩

/-- On a typical sample the asked disks and targets are finally the same. -/
theorem agree_eventually {Φ : FanSpace T Z} {z : Z} (hz : Typical (Φ.path z) (Φ.marks z) (startRim Φ.start)) (hp : ∀ a, Plain (Φ.path z a))
    (ω0 : Ω) {A : Finset (List ℕ)} (hA : Closed A) (d : ℕ) {ws : ℕ → Option (ℝ × ℝ)} (hw : Near (startRim Φ.start) fun n => startRim (ws n)) :
    ∀ᶠ n in atTop, readout Φ ω0 A d z ∈ Agree T (toCoord (startRim Φ.start)) (toCoord (startRim (ws n))) A d := by
  have h0 : (startRim Φ.start).birth = [] ∧ 0 < (startRim Φ.start).rate := by cases Φ.start <;> simp [startRim, Rim.whole]
  have h1 : ∀ᶠ n in atTop, ∀ a ∈ A, a.length < d → askAt T (toCoord (startRim Φ.start)) a (readout Φ ω0 A d z) =
      askAt T (toCoord (startRim (ws n))) a (readout Φ ω0 A d z) := by
    refine (Filter.eventually_all_finset A).2 fun a ha => ?_
    by_cases hd : a.length < d
    · filter_upwards [stable_index hz h0.1 h0.2 hw a] with n hn _
      have hr : ∀ R : Rim, rimAt T (toCoord R) a (readout Φ ω0 A d z) = toCoord (rimFrom (Φ.path z) [] R a) := fun R => by
        rw [← rimM_eq hp a [] R]
        refine rimM_congr a [] _ fun c hc _ => ?_
        have h2 : c ∈ A ∧ c.length < d := ⟨hA a ha c hc, hc.length_le.trans_lt hd⟩
        simp only [List.nil_append, readout, h2, and_self, ite_true]
        rfl
      refine askAt_start T ?_ ?_ ?_
      · rw [hr, hr]; exact hn.1.1.symm
      · rw [hr, hr]; exact Prod.ext hn.1.2.1.symm hn.1.2.2.symm
      · rw [hr, hr]
        change idxM _ (Φ.marks z) = idxM _ (Φ.marks z)
        rw [idxM_eq, idxM_eq]; exact hn.2.symm
    · exact Eventually.of_forall fun n h => absurd h hd
  exact h1

/-- The exceptional event is small when the start windows are close. -/
theorem exists_close {Φ : FanSpace T Z} (h : IsFan Φ) (ω0 : Ω) {A : Finset (List ℕ)} (hA : Closed A) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : Option (ℝ × ℝ), StartClose δ Φ.start w →
      Φ.law.map (readout Φ ω0 A d) (Agree T (toCoord (startRim Φ.start)) (toCoord (startRim w)) A d)ᶜ ≤ ENNReal.ofReal ε := by
  have := h.2.2.2.1
  have hR := measurable_readout h ω0 A d
  by_contra hcon
  push Not at hcon
  choose ws h1 h2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hm : ∀ n, MeasurableSet (readout Φ ω0 A d ⁻¹' (Agree T (toCoord (startRim Φ.start)) (toCoord (startRim (ws n))) A d)ᶜ) := fun n =>
    hR (measurableSet_agree h.1 _ _ A d).compl
  have h3 : Tendsto (fun n => Φ.law (readout Φ ω0 A d ⁻¹' (Agree T (toCoord (startRim Φ.start)) (toCoord (startRim (ws n))) A d)ᶜ)) atTop (𝓝 (Φ.law ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm ?_
    filter_upwards [typical_ae h] with z hz
    filter_upwards [agree_eventually hz.1 hz.2.1 ω0 hA d (near_start h1)] with n hn
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact hn
  rw [measure_empty] at h3
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  have h4 := h2 n
  rw [Measure.map_apply hR (measurableSet_agree h.1 _ _ A d).compl] at h4
  exact lt_asymm hn h4

theorem windowStability : WindowStability := by
  intro Ω Z _ _ _ _ T Φ hΦ A ε hε
  have hlaw := hΦ.1.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  let A' : Finset (List ℕ) := A.biUnion fun a => a.inits.toFinset
  have hmem : ∀ c, c ∈ A' ↔ ∃ a ∈ A, c <+: a := fun c => by simp [A', List.mem_inits]
  have hA' : Closed A' := fun a ha c hc => by
    obtain ⟨b, hb, h⟩ := (hmem a).1 ha
    exact (hmem c).2 ⟨b, hb, hc.trans h⟩
  let d := A.sup List.length + 1
  have hd : ∀ a ∈ A, a ∈ A' ∧ a.length < d := fun a ha =>
    ⟨(hmem a).2 ⟨a, ha, List.prefix_rfl⟩, Nat.lt_succ_of_le (Finset.le_sup (f := List.length) ha)⟩
  obtain ⟨δ, hδ, hclose⟩ := exists_close hΦ ω0 hA' d hε
  refine ⟨δ, hδ, fun Z' _ _ Ψ hΨ hs => ?_⟩
  have := hΦ.2.2.2.1
  have := hΨ.2.2.2.1
  have := standard_loopDisk
  have hag := agree hΦ hΨ ((typical_ae hΦ).mono fun z hz => hz.2) ((typical_ae hΨ).mono fun z hz => hz.2) ω0 hA' d
  obtain ⟨Q, q0, q1, q2, q3⟩ := couple_of_agree (measurable_readout hΦ ω0 A' d) (measurable_readout hΨ ω0 A' d) hag (hclose _ hs)
  have hs : {q : Z × Z' | ¬ (Φ.marks q.1 = Ψ.marks q.2 ∧ ∀ a ∈ A, Φ.node q.1 a = Ψ.node q.2 a)} ⊆
      {q | ¬ readout Φ ω0 A' d q.1 = readout Ψ ω0 A' d q.2} := fun q hq he => hq
    ⟨congrArg (fun x : Data Ω => x.2.2) he, fun a ha => by
      have h1 := congrFun (congrArg (fun x : Data Ω => x.1) he) a
      simpa only [readout, hd a ha, and_self, ite_true] using h1⟩
  exact ⟨Q, q0, q1, q2, (measure_mono hs).trans q3⟩

/-- **`P658.Gap2`.** The two named inputs are not needed: they are proved (P651, P662) and enter through `P660.node_law`. -/
theorem Gap2_of : CriticalFK.P658.Gap2 := fun _ _ => windowStability

end CriticalFK.P908
#print axioms CriticalFK.P908.Gap2_of
