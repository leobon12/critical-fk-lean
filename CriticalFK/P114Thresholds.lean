import CriticalFK.P114Stops
import CriticalFK.S05Statements4
import MoT.S06P1

/-! P114: a stopping time of the lengths which stops at a jump almost surely when it
survives, without knowing that the lifetime is finite: after a fixed time the threshold
goes to zero so fast that a jump is found. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

/-- Events of the lengths up to `t` are in the completed past of the records. -/
theorem stop_of_prefix (P : Measure E) {T : LengthPath → ℝ≥0}
    (h : ∀ t, MeasurableSet[prefixSigma t] {z | T z ≤ t}) :
    IsCompletedLengthStop P fun e => T e.lengths := by
  intro t
  refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
  refine (le_sup_left : lengthPast u.val ≤ nullCompletion P (lengthPast u.val)) _ ?_
  obtain ⟨B, hB, he⟩ := h t
  have hm : Measurable fun w : ℝ≥0 → Split => fun s => w (min s t) :=
    measurable_pi_iff.2 fun s => measurable_pi_apply _
  refine ⟨(fun w : ℝ≥0 → Split => fun s => w (min s t)) ⁻¹' B, hm hB, ?_⟩
  ext e
  have h1 : (fun s => stoppedPath e.lengths u.val (min s t)) = stoppedPath e.lengths t := by
    funext s
    simp only [stoppedPath]
    rw [min_eq_left ((min_le_right s t).trans u.2.le)]
  have h2 : e.lengths ∈ {z | T z ≤ t} ↔ stoppedPath e.lengths t ∈ B := by rw [← he]; rfl
  simp only [mem_preimage, h1]
  exact h2.symm

theorem measurable_parts : Measurable fun e : E =>
    (e.geometry, e.lengths, e.lifetime, e.remaining, e.offspring) := comap_measurable _

theorem measurable_lengths : Measurable fun e : E => e.lengths :=
  measurable_fst.comp (measurable_snd.comp measurable_parts)

theorem measurable_lifetime : Measurable fun e : E => e.lifetime :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_parts))

theorem measurable_offspring (n : ℕ) : Measurable fun e : E => e.offspring n :=
  (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_parts))))

theorem measurableSet_survives (t : ℝ≥0) : MeasurableSet {e : E | Survives e t} :=
  measurableSet_lt measurable_const measurable_lifetime

theorem prefix_le (t : ℝ≥0) : prefixSigma t ≤ (inferInstance : MeasurableSpace LengthPath) := by
  refine Measurable.comap_le ?_
  exact measurable_pi_iff.2 fun s =>
    (measurable_pi_apply (min s t)).comp measurable_subtype_coe

theorem measurableSet_selected {T : E → ℝ≥0} (hT : Measurable T) :
    MeasurableSet {e : E | SelectedJump e (T e)} := by
  have ht : Measurable fun c : PinchDisk S05.D => c.time :=
    (measurable_fst.comp measurable_snd).comp (comap_measurable
      (fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive, c.perimeter, c.root,
        c.chart, c.prime, c.boundary)))
  have h0 : Measurable fun o : Option (PinchDisk S05.D) => o.elim (none : Option ℝ≥0)
      fun c => some c.time := MoT.S06P1.measurable_elim _ (MoT.measurable_some.comp ht)
  have e : {e : E | SelectedJump e (T e)} = ⋃ n, ({e : E | (e.offspring n).elim 0 (fun c => c.time) = T e} ∩
      {e : E | (e.offspring n).elim false (fun _ => true) = true}) := by
    ext e
    simp only [SelectedJump, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine exists_congr fun n => ?_
    rcases e.offspring n with _ | c <;> simp
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun
      ((MoT.S06P1.measurable_elim 0 ht).comp (measurable_offspring n)) hT
  · exact ((MoT.S06P1.measurable_elim false measurable_const).comp (measurable_offspring n))
      (measurableSet_singleton true)

/-- No jump above `ε` in `(a, b]`, but survival up to `L`. -/
def quiet (L a b : ℝ≥0) (ε : ℝ) : Set E :=
  {e | Survives e L ∧ ¬ ∃ i, ∃ u ∈ Ioc a b, ε < |sideValue (jump e.lengths u) i|}

theorem measurableSet_quiet (L a b : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (quiet L a b ε) := by
  have h : MeasurableSet {z : LengthPath | ∃ i, ∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|} := by
    have : {z : LengthPath | ∃ i, ∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|} =
        ⋃ i : Bool, {z | ∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion]
    rw [this]
    exact MeasurableSet.iUnion fun i => prefix_le b _ (P101.measurableSet_jump a le_rfl hε i)
  exact (measurableSet_survives L).inter (measurable_lengths h).compl

/-- **The thresholds.** If every piece of the interval has a jump almost surely on survival,
the thresholds after the first piece can be chosen so small that a hit exists. -/
theorem exists_thresholds (μ : Measure E) [IsFiniteMeasure μ] (c : ℕ → ℝ≥0) (L : ℝ≥0)
    (hact : ∀ k, ∀ᵐ e ∂μ, Survives e L →
      ∃ i, ∃ u ∈ Ioc (c k) (c (k + 1)), sideValue (jump e.lengths u) i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, δ 0 = ε ∧ (∀ k, 0 < δ k) ∧
      ∀ᵐ e ∂μ, Survives e L → (hits c δ e.lengths).Nonempty := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have h1 : ∀ k : ℕ, ∃ n : ℕ,
      μ (quiet L (c k) (c (k + 1)) (1 / ((n : ℝ) + 1))) < (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hanti : Antitone fun n : ℕ => quiet L (c k) (c (k + 1)) (1 / ((n : ℝ) + 1)) := by
      intro n m hnm e he
      refine ⟨he.1, fun ⟨i, u, hu, h⟩ => he.2 ⟨i, u, hu, ?_⟩⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)).trans_lt h
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (measurableSet_quiet L (c k) (c (k + 1)) (hpos n)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hz : μ (⋂ n : ℕ, quiet L (c k) (c (k + 1)) (1 / ((n : ℝ) + 1))) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hact k] with e he hmem
      rw [mem_iInter] at hmem
      obtain ⟨i, u, hu, hne⟩ := he (hmem 0).1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
      exact (hmem n).2 ⟨i, u, hu, hn⟩
    rw [hz] at hlim
    have hp : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by simp) k
    exact ((hlim.eventually (gt_mem_nhds hp))).exists
  choose n hn using h1
  refine ⟨fun k => if k = 0 then ε else 1 / ((n k : ℝ) + 1), if_pos rfl, fun k => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hε
    · exact hpos _
  · set δ : ℕ → ℝ := fun k => if k = 0 then ε else 1 / ((n k : ℝ) + 1) with hδ
    have hle : ∀ k : ℕ, μ {e | Survives e L ∧ ¬ (hits c δ e.lengths).Nonempty} ≤
        (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      intro k
      refine (measure_mono ?_).trans (hn (k + 1)).le
      rintro e ⟨hs, hno⟩
      refine ⟨hs, fun ⟨i, u, hu, h⟩ => hno ⟨u, k + 1, hu, i, ?_⟩⟩
      simpa [hδ] using h
    have h0 : μ {e | Survives e L ∧ ¬ (hits c δ e.lengths).Nonempty} = 0 := by
      refine le_antisymm (ge_of_tendsto' ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).comp (tendsto_add_atTop_nat 1)) hle) zero_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with e he hs
    by_contra hno
    exact he ⟨hs, hno⟩

end CriticalFK.P114
