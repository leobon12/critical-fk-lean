import CriticalFK.P1714

/-! P1594: a set of words which is rare for the peeling is rare for every caller of the fan of one disk
which is named by rules. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1594
open I01 S48 P1664 P1714
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- The rule which tells whether the word of the caller lies in `B`. -/
def ind (B : Set (List F14.Step)) : Rule := fun w => if w ∈ B then some 0 else none

theorem ind_some {B : Set (List F14.Step)} {w : List F14.Step} {i : ℕ} (h : ind B w = some i) : w ∈ B := by
  unfold ind at h
  by_contra hw
  rw [ite_eq_right hw] at h
  exact absurd h (by simp)

/-- The caller named by `fs` has a word in `B`. -/
def Any (w : Window) (fs : List Rule) (B : Set (List F14.Step)) : Set FanInput :=
  ⋃ C, fanHit w fs (.kid (ind B)) C

theorem any_measurable (w fs B) : MeasurableSet (Any w fs B) := .iUnion fun C => fanHit_measurable w fs _ C

section caller
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

/-- A caller above a caller with a step has a boundary. -/
theorem kid_pos (hc : P656.CallerValid c) {fs : List Rule} {f : Rule} {D}
    (h : found x c fs (.kid f) = some D) : 0 < c.disk.filling.1 := by
  by_contra h0
  have ht : callerTrace x c = [] := P910.trace_nil (P659.target_zero hc (by omega))
  cases fs with
  | cons g fs =>
    obtain ⟨i, ev, -, h1, -⟩ := found_cons h
    simp [ht] at h1
  | nil =>
    replace h : spotAt x c (.kid f) = some D := h
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    simp [ht] at h

theorem kid_word {B : Set (List F14.Step)} {D} (h : found x c [] (.kid (ind B)) = some D) : callerSteps x c ∈ B := by
  replace h : spotAt x c (.kid (ind B)) = some D := h
  obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.1 h
  exact ind_some hi
end caller

/-- The word of the root. -/
theorem root_word {δ : ℝ≥0∞} {B : Set (List F14.Step)} (h : ∀ b, S08.peelingSequenceLaw b {s | stopWord s ∈ B} ≤ δ)
    {k : ℕ} (hk : 2 ≤ k) {w : Window} (hw : P657.ValidWindow k w) :
    fanLaw k {x | (rootRecord w x).2.1 ∈ B} ≤ δ := by
  obtain ⟨hr, hn⟩ := P798.Gap1_of
  have hW := (hn k hk w hw).1.2
  have := P163.countable_step
  have := P163.countable_lengths
  have : IsProbabilityMeasure (fanLaw k) := P910.fan_prob k
  have h1 : fanLaw k {x | (rootRecord w x).2.1 ∈ B} ≤
      ∑' b, ∑' l : B, fanLaw k {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} := by
    refine (measure_mono (t := ⋃ b, ⋃ l : B, {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l}) fun x hx =>
      mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨⟨_, hx⟩, rfl, rfl⟩⟩).trans ?_
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => measure_iUnion_le _)
  have h2 : ∀ b l, fanLaw k {x | (rootRecord w x).1 = b ∧ (rootRecord w x).2.1 = l} =
      fanLaw k {x | (rootRecord w x).1 = b} * S08.peelingSequenceLaw b {s | stopWord s = l} := fun b l => by
    simpa using hW univ b l .univ
  have h3 : ∀ b, (∑' l : B, S08.peelingSequenceLaw b {s | stopWord s = l}) ≤ δ := by
    intro b
    refine le_trans (le_of_eq ?_) (h b)
    rw [← measure_iUnion]
    · congr 1; ext s; simp
    · intro l l' hl
      refine Set.disjoint_left.2 fun s h h' => hl (Subtype.ext ?_)
      exact (show stopWord s = l from h).symm.trans h'
    · exact fun l => P480.stopWord_measurable (measurableSet_singleton _)
  have h4 : ∑' b, fanLaw k {x | (rootRecord w x).1 = b} ≤ 1 := by
    rw [← measure_iUnion]
    · exact prob_le_one
    · intro l l' hl
      refine Set.disjoint_left.2 fun s h h' => hl ?_
      exact (show (rootRecord w s).1 = l from h).symm.trans h'
    · exact fun l => (hr w).fst (measurableSet_singleton _)
  calc _ ≤ _ := h1
    _ ≤ ∑' b, fanLaw k {x | (rootRecord w x).1 = b} * δ := by
      refine ENNReal.tsum_le_tsum fun b => ?_
      simp only [h2, ENNReal.tsum_mul_left]
      gcongr
      exact h3 b
    _ ≤ δ := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' h4

/-- A hit below a rule is a hit in the matching input of the named child. -/
theorem any_child {win : P657.Windows} (hwin : P657.WindowGeometry win) {w : Window} {v : FanInput × P910.Subs}
    (h2 : 2 ≤ v.1.1.1) (hw : P657.ValidWindow v.1.1.1 w) (hv : P657.BranchSeedMatch win w v)
    {f : Rule} {fs : List Rule} {B} (hh : v.1 ∈ Any w (f :: fs) B) :
    (rootRecord w v.1, v.2) ∈ ⋃ C, subHit f (win w) fs (.kid (ind B)) C := by
  obtain ⟨C, hh⟩ := mem_iUnion.1 hh
  refine mem_iUnion.2 ⟨C, ?_⟩
  obtain ⟨J, hJ, D, hD, rfl⟩ := hh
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
  change Ok f (win w) ((rootRecord w v.1).1, (rootRecord w v.1).2.1) ∧
    v.2 (pick f _) ∈ fanHit (win w _ (pick f _)) fs (.kid (ind B)) D.filling
  unfold Ok
  rw [hp]
  dsimp only
  rw [hsize]
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · obtain ⟨g1, g2⟩ := hwin v.1.1 h2 v.1.2 w hw J hJ i ev he hpos
    intro p hp'
    have hfr : (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev).fresh = false := by
      by_contra h
      have h3 := g1.1 (by simpa using h)
      exact absurd (hp'.symm.trans h3) (by simp)
    obtain ⟨lo, hi', h3, h4, h5, -⟩ := g2 hfr
    obtain rfl := Option.some.inj (hp'.symm.trans h3)
    exact ⟨h4, h5⟩
  · obtain ⟨J', hJ', φ, hs⟩ := hm i ev he hpos
    obtain ⟨D', h3, h4⟩ := seed_replay hs fs (.kid (ind B)) hf
    exact ⟨J', hJ', D', h3, h4⟩

theorem any_average {δ : ℝ≥0∞} {fs : List Rule} {B}
    (ih : ∀ n, 0 < n → ∀ v, Weak n v → fanLaw n (Any v fs B) ≤ δ)
    (f : Rule) (win : P657.Word → ℕ → Window) (μ : Measure P910.Rcd) [IsProbabilityMeasure μ] :
    (μ.bind fun q : P910.Rcd => (P910.subsLaw q.1 q.2.1).map (Prod.mk q))
      (⋃ C, subHit f win fs (.kid (ind B)) C) ≤ δ := by
  have hG : MeasurableSet (⋃ C, subHit f win fs (.kid (ind B)) C) :=
    .iUnion fun C => subHit_measurable f win fs _ C
  rw [Measure.bind_apply hG P910.kernel_measurable.aemeasurable]
  refine (lintegral_mono (g := fun _ => δ) fun q => ?_).trans (by simp)
  dsimp only
  rw [Measure.map_apply measurable_prodMk_left hG]
  by_cases h : Ok f win (q.1, q.2.1)
  · have hs : Prod.mk q ⁻¹' (⋃ C, subHit f win fs (.kid (ind B)) C) ⊆ Function.eval (pick f (q.1, q.2.1)) ⁻¹'
        Any (win (q.1, q.2.1) (pick f (q.1, q.2.1))) fs B := by
      intro y hy
      obtain ⟨C, hC⟩ := mem_iUnion.1 (show (q, y) ∈ _ from hy)
      exact mem_iUnion.2 ⟨C, hC.2⟩
    refine (measure_mono hs).trans ?_
    have hp := measurePreserving_eval_infinitePi (fun i => fanLaw (P910.size q.1 q.2.1 i)) (pick f (q.1, q.2.1))
    unfold P910.subsLaw
    rw [hp.measure_preimage (any_measurable _ _ _).nullMeasurableSet]
    exact ih _ h.1 _ h.2
  · refine (measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty).trans_le zero_le
    obtain ⟨C, hC⟩ := mem_iUnion.1 (show (q, y) ∈ _ from hy)
    exact h hC.1

theorem any_step {δ : ℝ≥0∞} {fs : List Rule} {B}
    (ih : ∀ n, 0 < n → ∀ v, Weak n v → fanLaw n (Any v fs B) ≤ δ) (f : Rule)
    {k : ℕ} (hk : 2 ≤ k) {w : Window} (hw : P657.ValidWindow k w) : fanLaw k (Any w (f :: fs) B) ≤ δ := by
  obtain ⟨win, hwin⟩ := P799.Gap2_of
  obtain ⟨hr, hn⟩ := P798.Gap1_of
  obtain ⟨Q, hQ, h1, h2, h3⟩ := P842.Gap5_of P841.Gap4_of P804.Gap7_of win hwin k hk w hw (hr w)
    (hn k hk w hw).1 (P800.Gap3_of k hk w hw)
  have hr' : Measurable fun v : FanInput × P910.Subs => rootRecord w v.1 := (hr w).comp measurable_fst
  have : IsProbabilityMeasure (Q.map fun v => rootRecord w v.1) :=
    (Measure.isProbabilityMeasure_map_iff hr'.aemeasurable).2 hQ
  have hG : MeasurableSet (⋃ C, subHit f (win w) fs (.kid (ind B)) C) :=
    .iUnion fun C => subHit_measurable f (win w) fs _ C
  have hp : ∀ᵐ v ∂Q, v.1.1.1 = k := by
    have h := P658.fanLaw_perimeter k
    rw [← h1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine le_trans ?_ (any_average ih f (win w) (Q.map fun v => rootRecord w v.1))
  rw [← h1, Measure.map_apply measurable_fst (any_measurable _ _ _)]
  refine (measure_mono_ae (t := (fun v => (rootRecord w v.1, v.2)) ⁻¹' ⋃ C, subHit f (win w) fs (.kid (ind B)) C) ?_).trans
    (le_of_eq ?_)
  · filter_upwards [h3, hp] with v hv hvk hh
    exact any_child hwin (hvk ▸ hk) (hvk ▸ hw) hv hh
  · rw [← Measure.map_apply (hr'.prodMk measurable_snd) hG]
    exact congrArg (fun m : Measure (P910.Rcd × P910.Subs) => m (⋃ C, subHit f (win w) fs (.kid (ind B)) C)) h2

/-- **Every caller of the fan of one disk.** -/
theorem fan_word {δ : ℝ≥0∞} {B : Set (List F14.Step)} (h : ∀ b, S08.peelingSequenceLaw b {s | stopWord s ∈ B} ≤ δ)
    (fs : List Rule) : ∀ k, 0 < k → ∀ w, Weak k w → fanLaw k (Any w fs B) ≤ δ := by
  induction fs with
  | nil =>
    intro k _ w hw
    by_cases hk : 2 ≤ k ∧ P657.ValidWindow k w
    · refine le_trans (measure_mono fun x hx => ?_) (root_word h hk.1 hk.2)
      obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hx
      change (rootRecord w x).2.1 ∈ B
      rw [(record_eq hJ w).2]
      exact kid_word hD
    · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
      filter_upwards [P658.fanLaw_perimeter k] with x hx hh
      obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hh
      subst hx
      replace hD : spotAt (seeded J x.2) (startCaller J x.2 w) (.kid (ind B)) = some D := hD
      obtain ⟨i, -, hD⟩ := Option.bind_eq_some_iff.1 hD
      simp [no_trace J x.2 hw hk] at hD
  | cons f fs ih =>
    intro k _ w hw
    by_cases hk : 2 ≤ k ∧ P657.ValidWindow k w
    · exact any_step ih f hk.1 hk.2
    · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
      filter_upwards [P658.fanLaw_perimeter k] with x hx hh
      obtain ⟨C, J, hJ, D, hD, -⟩ := mem_iUnion.1 hh
      obtain ⟨i, ev, -, he, -⟩ := found_cons hD
      subst hx
      simp [no_trace J x.2 hw hk] at he

end CriticalFK.P1594
