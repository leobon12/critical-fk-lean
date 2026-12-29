import CriticalFK.P1755Word
import CriticalFK.P1714
import CriticalFK.P1663Read

/-! P1755: a set of words which is unlikely at the root of the fan is unlikely at every caller which is named by rules, if one
controls the perimeters on the way. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1755
open I01 S48 P1664 P1714

/-- The rule which names a step only if the word is in `W`. -/
def seen (W : Set (List F14.Step)) : Rule := fun l => if l ∈ W then some 0 else none

/-- The caller below the rules `fs` has a word in `W`. -/
def deep (w : Window) (fs : List Rule) (W : Set (List F14.Step)) : Set FanInput :=
  ⋃ C : S08.Filling, fanHit w fs (.kid (seen W)) C

theorem deep_measurable (w : Window) (fs : List Rule) (W : Set (List F14.Step)) : MeasurableSet (deep w fs W) :=
  .iUnion fun C => P1714.fanHit_measurable w fs _ C

/-- A bound for the word given the split, for sets which see both. -/
theorem record_bound {k : ℕ} {w : Window} (h : WordGivenNumbers k w)
    (hm : Measurable fun x : FanInput => ((rootRecord w x).1, (rootRecord w x).2.1))
    (Z : Set P657.Word) {η : ℝ≥0∞} (hZ : ∀ b, S08.peelingSequenceLaw b {s | (b, stopWord s) ∈ Z} ≤ η) :
    fanLaw k {x | ((rootRecord w x).1, (rootRecord w x).2.1) ∈ Z} ≤ η := by
  have := P163.countable_step
  have := P163.countable_lengths
  have h1 (b : S08.SideLengths) (l : List F14.Step) : fanLaw k {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} =
      fanLaw k {x | (rootRecord w x).1 = b} * S08.peelingSequenceLaw b {s | stopWord s = l} := by
    simpa using h.2 univ b l .univ
  have hb (b) : MeasurableSet {x | (rootRecord w x).1 = b} := hm.fst (measurableSet_singleton b)
  have h2 (b : S08.SideLengths) : fanLaw k {x | (rootRecord w x).1 = b ∧ (b, (rootRecord w x).2.1) ∈ Z} ≤
      fanLaw k {x | (rootRecord w x).1 = b} * η := by
    let W : Set (List F14.Step) := {l | (b, l) ∈ Z}
    have e : {x | (rootRecord w x).1 = b ∧ (b, (rootRecord w x).2.1) ∈ Z} = ⋃ l : W, {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} := by
      ext x; simp [W]
    have e' : {s : S08.PeelingSequence | (b, stopWord s) ∈ Z} = ⋃ l : W, {s | stopWord s = l} := by ext x; simp [W]
    rw [e]
    refine (measure_iUnion_le _).trans ?_
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ← measure_iUnion, ← e']
    · exact mul_le_mul_right (hZ b) _
    · intro l l' hll
      exact Set.disjoint_left.2 fun s h2 h3 => hll (Subtype.ext (h2.symm.trans h3))
    · exact fun l => P488.measurable_stopWord (measurableSet_singleton _)
  calc _ ≤ fanLaw k (⋃ b, {x | (rootRecord w x).1 = b ∧ (b, (rootRecord w x).2.1) ∈ Z}) :=
        measure_mono fun x hx => mem_iUnion.2 ⟨_, rfl, hx⟩
    _ ≤ ∑' b, fanLaw k {x | (rootRecord w x).1 = b} * η := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h2)
    _ = fanLaw k (⋃ b, {x | (rootRecord w x).1 = b}) * η := by
        rw [ENNReal.tsum_mul_right, measure_iUnion _ hb]
        exact fun b b' hbb => Set.disjoint_left.2 fun s h2 h3 => hbb (h2.symm.trans h3)
    _ ≤ _ := mul_le_of_le_one_left zero_le prob_le_one

/-- The detached disk `i` belongs to a step of the word. -/
theorem size_mem (l : List F14.Step) : ∀ (b : S08.SideLengths) (i : ℕ), 0 < P910.size b l i → ∃ a ∈ l, a.child = P910.size b l i := by
  induction l with
  | nil => intro b i h; simp [P910.size] at h
  | cons a l ih =>
    intro b i h
    cases i with
    | zero => exact ⟨a, by simp, by simp [P910.size, S08.childPerimeters]⟩
    | succ i =>
      cases hc : S08.lengthStep b a with
      | none => simp [P910.size, S08.childPerimeters, hc] at h
      | some c =>
        have e : P910.size b (a :: l) (i+1) = P910.size c l i := by simp [P910.size, S08.childPerimeters, hc]
        rw [e] at h ⊢
        obtain ⟨a', h1, h2⟩ := ih c i h
        exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩

section caller
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

/-- A disk with a detached disk below it has a boundary. -/
theorem kid_pos (hc : P656.CallerValid c) {fs : List Rule} {f : Rule} {D}
    (h : found x c fs (.kid f) = some D) : 0 < c.disk.filling.1 := by
  by_contra h0
  have ht : callerTrace x c = [] := P910.trace_nil (P659.target_zero hc (by omega))
  cases fs with
  | cons f fs =>
    obtain ⟨i, ev, -, h1, -⟩ := found_cons h
    simp [ht] at h1
  | nil =>
    replace h : spotAt x c (.kid f) = some D := h
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    simp [ht] at h

theorem seen_mem {W : Set (List F14.Step)} {D} (h : found x c [] (.kid (seen W)) = some D) :
    callerSteps x c ∈ W ∧ callerTrace x c ≠ [] := by
  replace h : spotAt x c (.kid (seen W)) = some D := h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
  constructor
  · by_contra hn
    simp [seen, hn] at hi
  · intro ht; simp [ht] at h
end caller

/-- The split of the start caller sees the perimeter up to 2. -/
theorem split_perimeter_bound {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) :
    (callerSplit (seeded J u) (startCaller J u w)).perimeter ≤ D.1 + 2 := by
  have h := (P1663.split_bounds (x := seeded J u) (startCaller J u w)).2
  rwa [start_filling] at h

/-- The event of the named child in the matching inputs, for a child of bounded perimeter. -/
def below (f : Rule) (win : P657.Word → ℕ → Window) (fs : List Rule) (W : Set (List F14.Step)) (K : ℝ) :
    Set (P910.Rcd × P910.Subs) :=
  {p | (Ok f win (p.1.1, p.1.2.1) ∧ (P910.size p.1.1 p.1.2.1 (pick f (p.1.1, p.1.2.1)) : ℝ) ≤ K) ∧
    p.2 (pick f (p.1.1, p.1.2.1)) ∈ deep (win (p.1.1, p.1.2.1) (pick f (p.1.1, p.1.2.1))) fs W}

theorem below_measurable (f win fs W K) : MeasurableSet (below f win fs W K) := by
  have e : below f win fs W K = ⋃ V : P657.Word, {p : P910.Rcd × P910.Subs | (p.1.1, p.1.2.1) = V} ∩
      ({_p : P910.Rcd × P910.Subs | Ok f win V ∧ (P910.size V.1 V.2 (pick f V) : ℝ) ≤ K} ∩
        {p : P910.Rcd × P910.Subs | p.2 (pick f V) ∈ deep (win V (pick f V)) fs W}) := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(p.1.1, p.1.2.1), rfl, h1, h2⟩
    · rintro ⟨V, h, h1, h2⟩
      have h' : (p.1.1, p.1.2.1) = V := h
      subst h'
      exact ⟨h1, h2⟩
  rw [e]
  refine .iUnion fun V => .inter ?_ (.inter (.const _) ?_)
  · exact (measurable_fst.fst.prodMk measurable_fst.snd.fst) (MeasurableSet.of_discrete (s := {V}))
  · exact ((measurable_pi_apply _).comp measurable_snd) (deep_measurable _ _ _)

theorem below_le {fs : List Rule} {W : Set (List F14.Step)} {K : ℝ} {η : ℝ≥0∞}
    (ih : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ K → ∀ v, Weak n v → fanLaw n (deep v fs W) ≤ η)
    (f : Rule) (win : P657.Word → ℕ → Window) (μ : Measure P910.Rcd) [IsProbabilityMeasure μ] :
    (μ.bind fun q : P910.Rcd => (P910.subsLaw q.1 q.2.1).map (Prod.mk q)) (below f win fs W K) ≤ η := by
  have hG := below_measurable f win fs W K
  rw [Measure.bind_apply hG P910.kernel_measurable.aemeasurable]
  refine (lintegral_mono (g := fun _ => η) fun q => ?_).trans (by simp)
  dsimp only
  rw [Measure.map_apply measurable_prodMk_left hG]
  by_cases h : Ok f win (q.1, q.2.1) ∧ (P910.size q.1 q.2.1 (pick f (q.1, q.2.1)) : ℝ) ≤ K
  · have hs : Prod.mk q ⁻¹' below f win fs W K ⊆ Function.eval (pick f (q.1, q.2.1)) ⁻¹'
        deep (win (q.1, q.2.1) (pick f (q.1, q.2.1))) fs W := fun y hy => hy.2
    refine (measure_mono hs).trans ?_
    have hp := measurePreserving_eval_infinitePi (fun i => fanLaw (P910.size q.1 q.2.1 i)) (pick f (q.1, q.2.1))
    unfold P910.subsLaw
    rw [hp.measure_preimage (deep_measurable _ _ _).nullMeasurableSet]
    exact ih _ h.1.1 h.2 _ h.1.2
  · exact (measure_mono_null (t := ∅) (fun y hy => h hy.1) measure_empty).trans_le zero_le

/-- A hit below a rule is a hit in the matching input of the named child (as `P1714.hit_child`). -/
theorem deep_child {win : P657.Windows} (hwin : P657.WindowGeometry win) {w : Window} {v : FanInput × P910.Subs}
    (h2 : 2 ≤ v.1.1.1) (hw : P657.ValidWindow v.1.1.1 w) (hv : P657.BranchSeedMatch win w v)
    {f : Rule} {fs : List Rule} {W : Set (List F14.Step)} (hh : v.1 ∈ deep w (f :: fs) W) {K : ℝ}
    (hK : ∀ a ∈ (rootRecord w v.1).2.1, (a.child : ℝ) ≤ K) :
    (rootRecord w v.1, v.2) ∈ below f (win w) fs W K := by
  obtain ⟨C, J, hJ, D, hD, rfl⟩ := mem_iUnion.1 hh
  obtain ⟨J1, hJ1, hm⟩ := hv
  obtain rfl := Option.some.inj (hJ.symm.trans hJ1)
  obtain ⟨i, ev, hi, he, hf⟩ := found_cons hD
  obtain ⟨r1, r2⟩ := record_eq hJ w
  have hp : pick f ((rootRecord w v.1).1, (rootRecord w v.1).2.1) = i := by
    unfold pick; dsimp only; rw [r2, hi]; rfl
  have hpos : 0 < ev.child.filling.1 := by
    have h := kid_pos (P656.detached_valid (List.mem_of_getElem? he)) hf
    rwa [P910.detached_disk] at h
  have hsize : P910.size (rootRecord w v.1).1 (rootRecord w v.1).2.1 i = ev.child.filling.1 := by
    rw [r1, r2, P910.size_eq he]
  change (Ok f (win w) ((rootRecord w v.1).1, (rootRecord w v.1).2.1) ∧
    (P910.size (rootRecord w v.1).1 (rootRecord w v.1).2.1 (pick f _) : ℝ) ≤ K) ∧
      v.2 (pick f _) ∈ deep (win w _ (pick f _)) fs W
  unfold Ok
  rw [hp]
  dsimp only
  refine ⟨⟨⟨hsize ▸ hpos, ?_⟩, ?_⟩, ?_⟩
  · rw [hsize]
    obtain ⟨g1, g2⟩ := hwin v.1.1 h2 v.1.2 w hw J hJ i ev he hpos
    intro p hp'
    have hfr : (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev).fresh = false := by
      by_contra h
      have h3 := g1.1 (by simpa using h)
      exact absurd (hp'.symm.trans h3) (by simp)
    obtain ⟨lo, hi', h3, h4, h5, -⟩ := g2 hfr
    obtain rfl := Option.some.inj (hp'.symm.trans h3)
    exact ⟨h4, h5⟩
  · obtain ⟨a, ha, hac⟩ := size_mem (rootRecord w v.1).2.1 (rootRecord w v.1).1 i (hsize ▸ hpos)
    rw [← hac]; exact hK a ha
  · obtain ⟨J', hJ', φ, hs⟩ := hm i ev he hpos
    obtain ⟨D', h3, h4⟩ := seed_replay hs fs _ hf
    exact mem_iUnion.2 ⟨D'.filling, J', hJ', D', h3, rfl⟩

/-- **Down along the rules.** At the depth `j` the perimeter is at most `K j`, outside of the unlikely words `Z j`. -/
theorem walk_small {W : Set (List F14.Step)} {Z : ℕ → Set P657.Word} {K : ℕ → ℝ} {η : ℝ≥0∞} {d : ℕ}
    (hZ : ∀ j ≤ d, ∀ b, S08.peelingSequenceLaw b {s | (b, stopWord s) ∈ Z j} ≤ η)
    (hW : ∀ j ≤ d, ∀ b l, (b.perimeter : ℝ) ≤ K j + 2 → (b, l) ∉ Z j → l ∉ W)
    (hK : ∀ j ≤ d, ∀ b l, (b.perimeter : ℝ) ≤ K j + 2 → (b, l) ∉ Z j → ∀ a ∈ l, (a.child : ℝ) ≤ K (j+1))
    (fs : List Rule) : ∀ j, j + fs.length ≤ d → ∀ k : ℕ, 0 < k → (k : ℝ) ≤ K j → ∀ w, Weak k w →
      fanLaw k (deep w fs W) ≤ (fs.length + 1 : ℕ) * η := by
  induction fs with
  | nil =>
    intro j hj k hk hkK w hw
    by_cases hv : 2 ≤ k ∧ P657.ValidWindow k w
    swap
    · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (P658.fanLaw_perimeter k)))).trans zero_le
      rintro x hx (rfl : x.1.1 = k)
      obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hx
      exact (seen_mem hD).2 (no_trace J x.2 hw hv)
    obtain ⟨hr, hn⟩ := P798.Gap1_of
    simp only [List.length_nil, zero_add, Nat.cast_one, one_mul]
    refine (measure_mono_ae ?_).trans (record_bound (hn k hv.1 w hv.2).1 ((hr w).fst.prodMk (hr w).snd.fst) (Z j) (hZ j (by simpa using hj)))
    filter_upwards [P658.fanLaw_perimeter k] with x hx hh
    obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hh
    obtain ⟨r1, r2⟩ := record_eq hJ w
    by_contra hc
    refine hW j (by simpa using hj) _ _ ?_ hc (by rw [r2]; exact (seen_mem hD).1)
    rw [r1]
    have h3 := (split_perimeter_bound J x.2 w).trans (by rw [hx])
    have : ((callerSplit (seeded J x.2) (startCaller J x.2 w)).perimeter : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast h3
    push_cast at this; linarith
  | cons f fs ih =>
    intro j hj k hk hkK w hw
    by_cases hv : 2 ≤ k ∧ P657.ValidWindow k w
    swap
    · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (P658.fanLaw_perimeter k)))).trans zero_le
      rintro x hx (rfl : x.1.1 = k)
      obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hx
      obtain ⟨i, ev, -, he, -⟩ := found_cons hD
      simp [no_trace J x.2 hw hv] at he
    obtain ⟨hk2, hw2⟩ := hv
    simp only [List.length_cons] at hj ⊢
    obtain ⟨win, hwin⟩ := P799.Gap2_of
    obtain ⟨hr, hn⟩ := P798.Gap1_of
    obtain ⟨Q, hQ, h1, h2, h3⟩ := P842.Gap5_of P841.Gap4_of P804.Gap7_of win hwin k hk2 w hw2 (hr w)
      (hn k hk2 w hw2).1 (P800.Gap3_of k hk2 w hw2)
    have hr' : Measurable fun v : FanInput × P910.Subs => rootRecord w v.1 := (hr w).comp measurable_fst
    have : IsProbabilityMeasure (Q.map fun v => rootRecord w v.1) :=
      (Measure.isProbabilityMeasure_map_iff hr'.aemeasurable).2 hQ
    have hp : ∀ᵐ v ∂Q, v.1.1.1 = k := by
      have h := P658.fanLaw_perimeter k
      rw [← h1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hrz : Measurable fun x : FanInput => ((rootRecord w x).1, (rootRecord w x).2.1) := (hr w).fst.prodMk (hr w).snd.fst
    have hZm : MeasurableSet {x : FanInput | ((rootRecord w x).1, (rootRecord w x).2.1) ∈ Z j} :=
      hrz (MeasurableSet.of_discrete (s := Z j))
    have a1 := record_bound (hn k hk2 w hw2).1 hrz (Z j) (hZ j (by omega))
    have a2 := below_le (fun n h0 h4 v h5 => ih (j+1) (by omega) n h0 h4 v h5) f (win w) (Q.map fun v => rootRecord w v.1)
    have a3 : Q ((fun v => (rootRecord w v.1, v.2)) ⁻¹' below f (win w) fs W (K (j+1))) ≤ (fs.length + 1 : ℕ) * η := by
      rw [← Measure.map_apply (hr'.prodMk measurable_snd) (below_measurable _ _ _ _ _)]
      exact (le_of_eq (congrArg (fun m : Measure (P910.Rcd × P910.Subs) => m (below f (win w) fs W (K (j+1)))) h2)).trans a2
    have a4 : Q (Prod.fst ⁻¹' {x : FanInput | ((rootRecord w x).1, (rootRecord w x).2.1) ∈ Z j}) ≤ η := by
      rw [← Measure.map_apply measurable_fst hZm, h1]; exact a1
    rw [← h1, Measure.map_apply measurable_fst (deep_measurable _ _ _)]
    refine (measure_mono_ae (t := (Prod.fst ⁻¹' {x : FanInput | ((rootRecord w x).1, (rootRecord w x).2.1) ∈ Z j}) ∪
      ((fun v => (rootRecord w v.1, v.2)) ⁻¹' below f (win w) fs W (K (j+1)))) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add a4 a3).trans (le_of_eq ?_)))
    · filter_upwards [h3, hp] with v hv hvk hh
      by_cases hz : ((rootRecord w v.1).1, (rootRecord w v.1).2.1) ∈ Z j
      · exact .inl hz
      refine .inr (deep_child hwin (hvk ▸ hk2) (hvk ▸ hw2) hv hh (hK j (by omega) _ _ ?_ hz))
      obtain ⟨J, hJ, -⟩ := hv
      rw [(record_eq hJ w).1]
      have h3 := (split_perimeter_bound J v.1.2 w).trans (by rw [hvk])
      have : ((callerSplit (seeded J v.1.2) (startCaller J v.1.2 w)).perimeter : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast h3
      push_cast at this; linarith
    · push_cast; ring

end CriticalFK.P1755
#print axioms CriticalFK.P1755.walk_small
