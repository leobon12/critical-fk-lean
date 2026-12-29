import CriticalFK.P910Data
import CriticalFK.P910Good
import CriticalFK.P658Probability
import CriticalFK.P960Main
import CriticalFK.P651
import CriticalFK.P480Fresh

/-! P910: from the exploration by the tape to the root caller of the fan, for a fixed split and every window. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P910
open I01 S48 P798

/-- The conclusion is `Gap2` of the plan. -/
def RootTransfer : Prop :=
  ∀ (k : ℕ) (B : Set (S08.Filling × S08.SideLengths × List F14.Step)) (η : ℝ≥0∞), 2 ≤ k →
    (∀ y ∈ B, 0 < y.2.1.left ∧ 0 < y.2.1.right) →
    (∀ b : S08.SideLengths, b.perimeter = k →
      finiteLaw k {x | ∃ v ps, Explores x b v ps ∧ (x.1, b, v) ∈ B} ≤ P487.splitLaw k {b} * η) →
    ∀ w : P658.Window, fanLaw k (hit w [] 0 (through B)) ≤ η

theorem split_pos {k : ℕ} (hk : 2 ≤ k) {b : S08.SideLengths} (hb : b.perimeter = k) : P487.splitLaw k {b} ≠ 0 := by
  obtain ⟨m, n⟩ := b
  have hb' : m + n + 2 = k := hb
  have hK : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hm : ((m : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hK]; exact_mod_cast (by omega : m + 1 ≤ k - 1)
  have h0 : (0 : ℝ) ≤ (m : ℝ) / ((k - 1 : ℕ) : ℝ) := by positivity
  have hlt : (m : ℝ) / ((k - 1 : ℕ) : ℝ) < ((m : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) := div_lt_div_of_pos_right (by linarith) hK
  let p : unitInterval := ⟨_, h0, hlt.le.trans hm⟩
  let q : unitInterval := ⟨_, h0.trans hlt.le, hm⟩
  have hsub : Ico p q ⊆ splitOf k ⁻¹' {⟨m, n⟩} := by
    rintro u ⟨h1, h2⟩
    have h1' : (m : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ u := h1
    have h2' : (u : ℝ) < ((m : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) := h2
    rw [div_le_iff₀ hK] at h1'
    rw [lt_div_iff₀ hK] at h2'
    have hf : ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ = m :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h1')).2 ⟨h1', h2'⟩
    have hn : k - 2 = m + n := by omega
    simp only [mem_preimage, mem_singleton_iff, splitOf, hf, hn]
    congr 1 <;> omega
  rw [P487.splitLaw, Measure.map_apply (P487.splitOf_measurable k) (measurableSet_singleton _)]
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [unitInterval.volume_Ico, ENNReal.ofReal_pos]
  exact sub_pos.2 hlt

/-- The exploration by the tape, with split and coins taken apart. -/
theorem tape_le {k : ℕ} (hk : 2 ≤ k) {b : S08.SideLengths} (hb : b.perimeter = k) {B : Set (S08.Filling × S08.SideLengths × List F14.Step)}
    {η : ℝ≥0∞} (h : finiteLaw k {x | ∃ v ps, Explores x b v ps ∧ (x.1, b, v) ∈ B} ≤ P487.splitLaw k {b} * η) :
    P480.sampleLaw k {y | (y.1, b, (P480.ex b y).1) ∈ B} ≤ η := by
  let S : Set P480.Sample := {y | (y.1, b, (P480.ex b y).1) ∈ B}
  have hS : MeasurableSet S := by
    have hm : Measurable fun y : P480.Sample => (y.1, (P480.ex b y).1) :=
      measurable_fst.prodMk ((measurable_of_countable Prod.fst).comp (P480.ex_measurable b))
    exact hm (MeasurableSet.of_discrete (s := {q : S08.Filling × List F14.Step | (q.1, b, q.2) ∈ B}))
  let U : Set unitInterval := splitOf k ⁻¹' {b}
  have hU : MeasurableSet U := P487.splitOf_measurable k (measurableSet_singleton b)
  let V : Set (S08.Filling × ((unitInterval × (ℕ → unitInterval)) × (ℕ → Tape))) :=
    {q | q.2.1.1 ∈ U ∧ (q.1, q.2.1.2) ∈ S}
  have hV : MeasurableSet V :=
    ((measurable_snd.fst.fst) hU).inter ((measurable_fst.prodMk measurable_snd.fst.snd) hS)
  have h1 : finiteLaw k (Prod.map id P480.parts ⁻¹' V) = volume U * P480.sampleLaw k S := by
    rw [← Measure.map_apply (measurable_id.prodMap P480.parts_measurable) hV, P480.finiteLaw_parts,
      Measure.prod_apply hV]
    have e : ∀ D : S08.Filling, (((volume : Measure unitInterval).prod P480.seqLaw).prod P480.tapesLaw) (Prod.mk D ⁻¹' V) =
        volume U * P480.seqLaw (Prod.mk D ⁻¹' S) := by
      intro D
      have e1 : Prod.mk D ⁻¹' V = (U ×ˢ (Prod.mk D ⁻¹' S)) ×ˢ (univ : Set (ℕ → Tape)) := by
        ext q; simp [V]
      rw [e1, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    simp only [e]
    rw [lintegral_const_mul _ (measurable_of_countable _), P480.sampleLaw, Measure.prod_apply hS]
  have h2 : finiteLaw k (Prod.map id P480.parts ⁻¹' V) ≤ P487.splitLaw k {b} * η := by
    refine (measure_mono_ae ?_).trans h
    filter_upwards [P487.size_ae k] with x hx hq
    obtain ⟨q1, q2⟩ : splitOf k (x.2 [] 0) = b ∧ (x.1, b, (P480.ex b (x.1, fun i => x.2 [] (i + 1))).1) ∈ B := hq
    have hF := P480.ex_full (b := b) (x := (x.1, fun i => x.2 [] (i + 1))) (hx.trans hb.symm)
    obtain ⟨ps, hp, -⟩ := P480.explores_of_full (x := x) (b := b) (hx.symm ▸ hk) (by rw [hx]; exact q1.symm) hF
    exact ⟨_, ps, hp, q2⟩
  have h3 : volume U = P487.splitLaw k {b} := by
    rw [P487.splitLaw, Measure.map_apply (P487.splitOf_measurable k) (measurableSet_singleton b)]
  rw [h1, h3] at h2
  have : IsProbabilityMeasure (P487.splitLaw k) :=
    (Measure.isProbabilityMeasure_map_iff (P487.splitOf_measurable k).aemeasurable).2 inferInstance
  exact (ENNReal.mul_le_mul_iff_right (split_pos hk hb) (measure_ne_top _ _)).1 h2

/-- What a hit at the root says about numbers and route. -/
def seen (k : ℕ) (w : P658.Window) (B : Set (S08.Filling × S08.SideLengths × List F14.Step)) (D : S08.Filling) :
    Set (P800.Observation × P800.Fillings) :=
  {p | 0 < firstSlot k w p.1.2 ∧ (P800.rerootF D (sourceSlot k w p.1.2), p.1.1.1, p.1.1.2) ∈ B}

theorem seen_measurable (k : ℕ) (w : P658.Window) (B) (D : S08.Filling) : MeasurableSet (seen k w B D) := by
  have hm : Measurable fun p : P800.Observation × P800.Fillings =>
      ((firstSlot k w p.1.2, sourceSlot k w p.1.2), p.1.1) :=
    (((firstSlot_measurable k w).comp measurable_fst.snd).prodMk ((sourceSlot_measurable k w).comp measurable_fst.snd)).prodMk
      measurable_fst.fst
  exact hm (MeasurableSet.of_discrete (s := {q : (ℕ × ℕ) × (S08.SideLengths × List F14.Step) | 0 < q.1.1 ∧ (P800.rerootF D q.1.2, q.2.1, q.2.2) ∈ B}))

/-- No target: one side is empty. -/
theorem no_target {n : ℕ} {x : FiniteSample n} {k s : ℕ} {w : P658.Window} {c : FanCaller (ST1.representative x.1.1)}
    (h : P960.Start k w s c) (hc : c.target x = none) : (callerSplit x c).right = 0 := by
  have hs : s < c.disk.boundary.length := by rw [h.length]; exact h.lt
  have ha : c.active = c.disk.boundary[s] := by
    simp only [FanCaller.active, h.source, List.getElem?_eq_getElem hs, Option.getD_some]
  have hi : c.disk.boundary.idxOf c.active = s := by rw [ha]; exact h.nodup.idxOf_getElem _ _
  have hk := h.lt
  unfold callerSplit
  rw [hc, Option.getD_none, hi, h.source, P960.frameAt_lengths, h.length]
  simp only [P800.canonicalSplit, frameAt, S08.SlotFrame.lengths, List.length_reverse, List.length_drop,
    List.length_take, List.length_rotate, List.length_range]
  rw [Nat.mod_eq_of_lt hk, Nat.add_sub_cancel_left, Nat.mod_self]
  omega

theorem hit_seen {k : ℕ} (hk : 0 < k) {w : P658.Window} {B : Set (S08.Filling × S08.SideLengths × List F14.Step)}
    (hB : ∀ y ∈ B, 0 < y.2.1.left ∧ 0 < y.2.1.right) (D : S03.Disk k) (u : Seeds) (h : ((⟨k, D⟩, u) : FanInput) ∈ hit w [] 0 (through B)) :
    P960.shown k w ⟨k, D⟩ (rootNumbers (⟨k, D⟩, u)) u ∈ seen k w B ⟨k, D⟩ := by
  obtain ⟨J, hJ, c, hc, -, E, r, τ, ps, h1, -, h2⟩ := h
  have hc' : startCaller J u w = c := Option.some.inj hc
  have hr : rootNumbers (⟨k, D⟩, u) = P657.numbersAt J.interior.key u := by simp only [rootNumbers, hJ]; rfl
  have hst := P960.start_root J u w hk
  have hf : 0 < firstSlot k w (rootNumbers (⟨k, D⟩, u)) := by
    by_contra hn
    have h3 : ¬ ∃ j, Eligible k w (slot k (targetSeed u J.interior.key j)) := fun he => hn (by
      rw [hr]
      change 0 < firstSlot k w (sourceSeed u J.interior.key, targetSeed u J.interior.key)
      rw [firstSlot, dite_eq_left he]
      exact (Nat.find_spec he).1)
    have hp : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
    have h4 : (startCaller J u w).target (seeded J u) = none := by
      unfold FanCaller.target
      rw [dite_eq_right]
      rintro ⟨j, hj⟩
      have := (hst.good j).1 hj
      rw [hp] at this
      exact h3 ⟨j, this⟩
    have h5 := no_target hst h4
    have h6 := (hB _ h2).2
    change 0 < (callerSplit (seeded J u) c).right at h6
    rw [← hc', h5] at h6
    exact lt_irrefl _ h6
  have hg := P960.root_eq_glue ⟨k, D⟩ hk u w hf
  have h7 : P960.shown k w ⟨k, D⟩ (rootNumbers (⟨k, D⟩, u)) u = (P800.observation w (⟨k, D⟩, u), P657.fillings w (⟨k, D⟩, u)) := hg.symm
  rw [h7]
  have h8 : P800.observation w (⟨k, D⟩, u) = ((callerSplit (seeded J u) (startCaller J u w),
      callerSteps (seeded J u) (startCaller J u w)), rootNumbers (⟨k, D⟩, u)) := by
    simp only [P800.observation, P800.wordOf, rootRecord, hJ]
  refine ⟨by rw [h8]; exact hf, ?_⟩
  have h9 : E = P800.rerootF ⟨k, D⟩ (sourceSlot k w (rootNumbers (⟨k, D⟩, u))) := by
    have a1 : P480.Rer c.sourceIndex E c.disk.filling := ⟨r, h1⟩
    have a2 : c.sourceIndex = sourceSlot k w (rootNumbers (⟨k, D⟩, u)) := by rw [← hc', hr]; exact hst.source
    have a3 : c.disk.filling = ⟨k, D⟩ := root_filling hc
    rw [a2, a3] at a1
    exact a1.left_unique (P651.reroot_spec D _)
  rw [h8]
  dsimp only
  rw [hc', ← h9]
  exact h2

/-- **The transfer**, from the law of the physical route on one disk. -/
theorem transfer_of (hR : P800.PhysicalRouteLaw) : RootTransfer := by
  intro k B η hk hB h w
  have hk0 : 0 < k := by omega
  let A : S03.Disk k → Set (P800.Observation × P800.Fillings) := fun D => seen k w B ⟨k, D⟩
  -- one disk
  have h1 (D : S03.Disk k) : seedsLaw {u | ((⟨k, D⟩, u) : FanInput) ∈ hit w [] 0 (through B)} ≤
      ∫⁻ z, seedsLaw {u | P960.shown k w ⟨k, D⟩ z u ∈ A D} ∂numbersLaw := by
    obtain ⟨J, hJ, -⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k, D⟩ hk0).1
    have hr (u : Seeds) : rootNumbers (⟨k, D⟩, u) = P657.numbersAt J.interior.key u := by simp only [rootNumbers, hJ]; rfl
    have hs : {u | ((⟨k, D⟩, u) : FanInput) ∈ hit w [] 0 (through B)} ⊆
        {u | (P960.lane u, P657.numbersAt J.interior.key u) ∈ {p : (ℕ → ℝ) × Numbers | P960.shown k w ⟨k, D⟩ p.2 (P960.back p.1) ∈ A D}} := by
      intro u hu
      have := hit_seen hk0 hB D u hu
      rw [hr, P960.shown_lane] at this
      exact this
    refine (measure_mono hs).trans (le_of_eq ((P960.fresh_signs J.interior.key
      ((P960.shown_measurable k w ⟨k, D⟩) (seen_measurable k w B ⟨k, D⟩))).trans ?_))
    refine lintegral_congr fun z => ?_
    congr 1
    ext u
    change P960.shown k w ⟨k, D⟩ z (P960.back (P960.lane u)) ∈ A D ↔ P960.shown k w ⟨k, D⟩ z u ∈ A D
    rw [← P960.shown_lane]
  -- fixed numbers
  have h2 (z : Numbers) : ∫⁻ D, seedsLaw {u | P960.shown k w ⟨k, D⟩ z u ∈ A D} ∂S03.criticalDisk k ≤ η := by
    by_cases hz : 0 < firstSlot k w z
    swap
    · have : ∀ D, seedsLaw {u | P960.shown k w ⟨k, D⟩ z u ∈ A D} = 0 := fun D =>
        measure_mono_null (t := ∅) (fun u hu => hz hu.1) measure_empty
      simp only [this, lintegral_zero]; exact zero_le
    have hgood : GoodNumbers k w z := by
      refine ⟨?_, hz, ?_⟩
      · cases w with
        | none => exact Nat.mod_lt _ hk0
        | some p => exact hk0
      · unfold firstSlot at hz ⊢
        split_ifs at hz ⊢ with he
        · exact Nat.mod_lt _ hk0
        · exact absurd hz (lt_irrefl _)
    obtain ⟨g1, g2, g3⟩ := P960.targetSlot_spec hgood
    set s := sourceSlot k w z
    set t := P960.targetSlot k w z
    set b := P800.canonicalSplit k s t
    have hb : b.perimeter = k := P960.canonicalSplit_perimeter g1 g2 g3
    let φ : S03.Disk k → ℝ≥0∞ := fun E => P480.seqLaw {v | ((⟨k, E⟩ : S08.Filling), b, (P480.ex b (⟨k, E⟩, v)).1) ∈ B}
    have h3 (D : S03.Disk k) : seedsLaw {u | P960.shown k w ⟨k, D⟩ z u ∈ A D} ≤ φ ((reroot D s).getD D) := by
      have hC : MeasurableSet {q : List F14.Step × P800.Fillings | (P800.rerootF ⟨k, D⟩ s, b, q.1) ∈ B} :=
        measurable_fst (MeasurableSet.of_discrete (s := {l : List F14.Step | (P800.rerootF ⟨k, D⟩ s, b, l) ∈ B}))
      have hm : Measurable (fun v => P800.detachedEx b (P800.rerootF ⟨k, D⟩ s, v)) :=
        (P800.detachedEx_measurable _).comp measurable_prodMk_left
      have e := Measure.map_apply (μ := seedsLaw) (P800.routeReadout_measurable ⟨k, D⟩ s t) hC
      rw [hR k hk D s t g1 g2 g3, Measure.map_apply hm hC] at e
      refine (measure_mono fun u hu => ?_).trans (e.symm.le.trans (measure_mono fun v hv => ?_))
      · exact hu.2
      · exact hv
    calc _ ≤ ∫⁻ D, φ ((reroot D s).getD D) ∂S03.criticalDisk k := lintegral_mono h3
      _ = ∫⁻ D, φ D ∂S03.criticalDisk k := by
        conv_rhs => rw [← P651.RootsFree_of.1 k s]
        rw [lintegral_map (measurable_of_countable φ) (measurable_of_countable _)]
      _ = P480.sampleLaw k {y | (y.1, b, (P480.ex b y).1) ∈ B} := by
        have hS : MeasurableSet {y : P480.Sample | (y.1, b, (P480.ex b y).1) ∈ B} := by
          have hm : Measurable fun y : P480.Sample => (y.1, (P480.ex b y).1) :=
            measurable_fst.prodMk ((measurable_of_countable Prod.fst).comp (P480.ex_measurable b))
          exact hm (MeasurableSet.of_discrete (s := {q : S08.Filling × List F14.Step | (q.1, b, q.2) ∈ B}))
        rw [P480.sampleLaw, Measure.prod_apply hS, P480.crit, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
        rfl
      _ ≤ η := tape_le hk hb (h b hb)
  -- the disk: a countable sum, so the hit may be not measurable
  have h4 : fanLaw k (hit w [] 0 (through B)) ≤ ∫⁻ D, seedsLaw {u | ((⟨k, D⟩, u) : FanInput) ∈ hit w [] 0 (through B)} ∂S03.criticalDisk k := by
    let H : Set FanInput := {x | x.2 ∈ toMeasurable seedsLaw {u | (x.1, u) ∈ hit w [] 0 (through B)}}
    have hH : MeasurableSet H := by
      have : H = ⋃ F : S08.Filling, {F} ×ˢ toMeasurable seedsLaw {u | (F, u) ∈ hit w [] 0 (through B)} := by
        ext ⟨F, u⟩; simp [H]
      rw [this]
      exact .iUnion fun F => (measurableSet_singleton F).prod (measurableSet_toMeasurable _ _)
    refine (measure_mono (show hit w [] 0 (through B) ⊆ H from fun x hx => subset_toMeasurable _ _ hx)).trans (le_of_eq ?_)
    rw [fanLaw, Measure.prod_apply hH, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    exact lintegral_congr fun D => measure_toMeasurable (μ := seedsLaw) {u | ((⟨k, D⟩, u) : FanInput) ∈ hit w [] 0 (through B)}
  refine h4.trans ((lintegral_mono h1).trans ?_)
  rw [lintegral_lintegral_swap]
  · refine (lintegral_mono h2).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  · exact (measurable_from_prod_countable_right fun D =>
      P960.section_measurable ⟨k, D⟩ (seen_measurable k w B ⟨k, D⟩)).aemeasurable

#print axioms transfer_of
end CriticalFK.P910
