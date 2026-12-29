import CriticalFK.P1664Plan
import CriticalFK.P1291Resume
import CriticalFK.P966Sizes
import CriticalFK.P910Branch

/-! P1714: events, extreme windows and the average over the record of the root, for `P1664.Gap2`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1714
open I01 S48 P1664 P564
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

abbrev Window := P657.Window

/-- Windows of the children: also `(0,1)`, where only the active slot is left. -/
def Weak (k : ℕ) (w : Window) : Prop := ∀ p, w = some p → p.1 < p.2 ∧ p.2 ≤ k

theorem fanHit_measurable (w : Window) (fs : List Rule) (s : Spot) (C : S08.Filling) :
    MeasurableSet (fanHit w fs s C) := by
  have e : fanHit w fs s C = ⋃ D : S08.Filling, {D} ×ˢ {u : Seeds | (D, u) ∈ fanHit w fs s C} := by
    ext ⟨D, u⟩; simp
  rw [e]
  refine .iUnion fun D => (measurableSet_singleton D).prod ?_
  cases hJ : joinedDisk D.2 with
  | none =>
    have : {u : Seeds | (D, u) ∈ fanHit w fs s C} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨J, h, -⟩
      exact absurd (hJ.symm.trans h) (by simp)
    rw [this]; exact .empty
  | some J =>
    have hm : Measurable (β := Option (EmbeddedDisk (ST1.representative J.sample.1)))
        fun u : Seeds => found (seeded J u) (startCaller J u w) fs s := by
      cases w with
      | some p => exact found_measurable J.sample fs s _
      | none =>
        exact P564.measurable_varying (B := Option (EmbeddedDisk (ST1.representative J.sample.1)))
          (f := fun (u : Seeds) (d : FanCaller (ST1.representative J.sample.1)) =>
            found (k := J.index) (J.sample,u) d fs s)
          (fun d => found_measurable J.sample fs s d) (freshCaller_measurable J.sample J.interior true)
    have : {u : Seeds | (D, u) ∈ fanHit w fs s C} =
        (fun u : Seeds => found (seeded J u) (startCaller J u w) fs s) ⁻¹'
          {o | ∃ E : EmbeddedDisk (ST1.representative J.sample.1), o = some E ∧ E.filling = C} := by
      ext u
      constructor
      · rintro ⟨J', h, E, h1, h2⟩
        obtain rfl := Option.some.inj (hJ.symm.trans h)
        exact ⟨E, h1, h2⟩
      · rintro ⟨E, h1, h2⟩; exact ⟨J, hJ, E, h1, h2⟩
    rw [this]
    exact hm .of_discrete

section caller
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

theorem found_cons {f : Rule} {fs : List Rule} {s : Spot} {D} (h : found x c (f :: fs) s = some D) :
    ∃ i ev, f (callerSteps x c) = some i ∧ (callerTrace x c)[i]? = some ev ∧
      found x (detachedCaller x c ev) fs s = some D := by
  unfold found walk at h
  obtain ⟨c', hc', hD⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨i, hi, hc'⟩ := Option.bind_eq_some_iff.1 hc'
  obtain ⟨e, he, hc'⟩ := Option.bind_eq_some_iff.1 hc'
  exact ⟨i, e, hi, he, by unfold found; rw [hc']; exact hD⟩

/-- A detached disk is the whole disk of the detached caller. -/
theorem found_kid (f : Rule) : found x c [] (.kid f) = found x c [f] .whole := by
  simp only [found, walk, spotAt, Option.bind_some, Option.bind_assoc]
  congr 1; funext i
  cases (callerTrace x c)[i]? with
  | none => rfl
  | some e => simp [P910.detached_disk]

/-- Below a disk without boundary there is no disk with boundary. -/
theorem found_pos (hc : P656.CallerValid c) {fs : List Rule} {s : Spot} {D}
    (h : found x c fs s = some D) (hD : 0 < D.filling.1) : 0 < c.disk.filling.1 := by
  by_contra h0
  have h0 : c.disk.filling.1 = 0 := by omega
  have ht : callerTrace x c = [] := P910.trace_nil (P659.target_zero hc h0)
  cases fs with
  | cons f fs =>
    obtain ⟨i, ev, -, h1, -⟩ := found_cons h
    simp [ht] at h1
  | nil =>
    replace h : spotAt x c s = some D := h
    cases s with
    | whole => obtain rfl := Option.some.inj h; omega
    | kid f =>
      obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
      simp [ht] at h
    | front f =>
      obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      unfold P660.stateOf at hz
      split_ifs at hz
      · obtain rfl := Option.some.inj hz
        unfold PeelState.pointedDisk at hD
        rw [P966.reroot_degree] at hD
        dsimp only at hD
        omega
      · simp [ht] at hz
end caller

theorem start_filling {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window) :
    (startCaller J u w).disk.filling = D := P910.root_filling (w := w) (u := u) rfl

/-- No step at perimeter 1 and none if only the active slot is eligible. -/
theorem no_trace {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) {w : Window} (hw : Weak D.1 w)
    (hn : ¬ (2 ≤ D.1 ∧ P657.ValidWindow D.1 w)) : callerTrace (seeded J u) (startCaller J u w) = [] := by
  refine P910.trace_nil ?_
  by_contra ht
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 ht
  have h2 := P656.target_perimeter (P656.fan_valid D J u w [] rfl) (by rw [ht]; rfl)
  rw [start_filling] at h2
  refine hn ⟨h2, ?_⟩
  rintro ⟨p1, p2⟩ rfl
  obtain ⟨h5, h6⟩ := hw _ rfl
  dsimp only at h5 h6
  refine ⟨h5, h6, ?_⟩
  obtain ⟨h3, h4⟩ := P656.target_spec ht
  have h3' : t ∈ (J.interior.boundary.take p2).drop p1 := h3
  have h4' : t ≠ J.interior.boundary[0]?.getD 0 := h4
  have hlen : J.interior.boundary.length = D.1 := P656.boundary_length _
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h3'
  rw [List.length_drop, List.length_take, hlen] at hn
  change 2 ≤ p2
  by_contra h7
  have h8 : p1 + n = 0 := by omega
  rw [List.getElem_drop, List.getElem_take] at he
  refine h4' ?_
  rw [← he, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]
  simp only [h8]

/-- Rooting at the slot 0 changes nothing. -/
theorem reroot_zero {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (h : 0 < D.filling.1) :
    (D.rerootAt 0).filling = D.filling := by
  obtain ⟨E, r, h1, h2⟩ := P1291.rerootAt_root D h
  rw [h1]
  have h3 : P480.Rer 0 D.filling D.filling :=
    ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by
      simp [Nat.mod_eq_of_lt hm]⟩
  exact P480.Rer.left_unique (⟨r, h2⟩ : P480.Rer 0 E D.filling) h3

/-- The disk itself is critical. -/
theorem spread_self {k : ℕ} {A : S08.Filling → Set FanInput}
    (h : ∀ C, ∀ᵐ x ∂fanLaw k, x ∈ A C → x.1 = C) : Spread fun C => fanLaw k (A C) := by
  refine ⟨fun n => if n = k then 1 else 0, by rw [tsum_ite_eq], fun C _ => ?_⟩
  have h1 : fanLaw k (A C) ≤ P480.crit k {C} := by
    refine (measure_mono_ae (t := Prod.fst ⁻¹' {C}) (h C)).trans (le_of_eq ?_)
    have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    have hp : (fanLaw k).map Prod.fst = P480.crit k := by
      change ((P480.crit k).prod seedsLaw).map Prod.fst = _
      rw [Measure.map_fst_prod]; simp
    rw [← hp, Measure.map_apply measurable_fst (measurableSet_singleton C)]
  dsimp only
  split_ifs with hk
  · rw [hk, one_mul]; exact h1
  · rw [P480.crit_other hk] at h1
    simpa using h1

theorem spread_null {k : ℕ} {A : S08.Filling → Set FanInput}
    (h : ∀ C, ∀ᵐ x ∂fanLaw k, x ∉ A C) : Spread fun C => fanLaw k (A C) :=
  spread_self fun C => (h C).mono fun _ hx hx' => (hx hx').elim

/-- Number of the step which the rule names. -/
def pick (f : Rule) (W : P657.Word) : ℕ := (f W.2).getD 0
/-- The named child has a boundary and a correct window. -/
def Ok (f : Rule) (win : P657.Word → ℕ → Window) (W : P657.Word) : Prop :=
  0 < P910.size W.1 W.2 (pick f W) ∧ Weak (P910.size W.1 W.2 (pick f W)) (win W (pick f W))

def subHit (f : Rule) (win : P657.Word → ℕ → Window) (fs : List Rule) (s : Spot) (C : S08.Filling) :
    Set (P910.Rcd × P910.Subs) :=
  {p | Ok f win (p.1.1, p.1.2.1) ∧
    p.2 (pick f (p.1.1, p.1.2.1)) ∈ fanHit (win (p.1.1, p.1.2.1) (pick f (p.1.1, p.1.2.1))) fs s C}

theorem subHit_measurable (f win fs s C) : MeasurableSet (subHit f win fs s C) := by
  have e : subHit f win fs s C = ⋃ W : P657.Word, {p : P910.Rcd × P910.Subs | (p.1.1, p.1.2.1) = W} ∩
      ({_p : P910.Rcd × P910.Subs | Ok f win W} ∩
        {p : P910.Rcd × P910.Subs | p.2 (pick f W) ∈ fanHit (win W (pick f W)) fs s C}) := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(p.1.1, p.1.2.1), rfl, h1, h2⟩
    · rintro ⟨W, h, h1, h2⟩
      have h' : (p.1.1, p.1.2.1) = W := h
      subst h'
      exact ⟨h1, h2⟩
  rw [e]
  refine .iUnion fun W => .inter ?_ (.inter (.const _) ?_)
  · exact (measurable_fst.fst.prodMk measurable_fst.snd.fst) (MeasurableSet.of_discrete (s := {W}))
  · exact ((measurable_pi_apply _).comp measurable_snd) (fanHit_measurable _ _ _ _)

/-- **The average over the record.** -/
theorem average {fs : List Rule} {s : Spot}
    (ih : ∀ n, 0 < n → ∀ v, Weak n v → Spread fun C => fanLaw n (fanHit v fs s C))
    (f : Rule) (win : P657.Word → ℕ → Window) (μ : Measure P910.Rcd) [IsProbabilityMeasure μ] :
    Spread fun C => (μ.bind fun q : P910.Rcd => (P910.subsLaw q.1 q.2.1).map (Prod.mk q)) (subHit f win fs s C) := by
  let g : P657.Word → ℕ → ℝ≥0∞ := fun W =>
    if h : Ok f win W then (ih _ h.1 _ h.2).choose else 0
  have hg1 : ∀ W, ∑' n, g W n ≤ 1 := by
    intro W
    by_cases h : Ok f win W
    · simp only [g, dite_eq_left h]; exact (ih _ h.1 _ h.2).choose_spec.1
    · simp only [g, dite_eq_right h]; simp
  have hw : Measurable fun q : P910.Rcd => ((q.1, q.2.1) : P657.Word) :=
    measurable_fst.prodMk measurable_snd.fst
  have hm : ∀ n, Measurable fun q : P910.Rcd => g (q.1, q.2.1) n := fun n =>
    (measurable_of_countable fun W => g W n).comp hw
  refine ⟨fun n => ∫⁻ q, g (q.1, q.2.1) n ∂μ, ?_, fun C hC => ?_⟩
  · rw [← lintegral_tsum fun n => (hm n).aemeasurable]
    exact (lintegral_mono fun q => hg1 _).trans (by simp)
  · have hG := subHit_measurable f win fs s C
    dsimp only
    rw [Measure.bind_apply hG P910.kernel_measurable.aemeasurable, ← lintegral_mul_const _ (hm _)]
    refine lintegral_mono fun q => ?_
    dsimp only
    rw [Measure.map_apply measurable_prodMk_left hG]
    by_cases h : Ok f win (q.1, q.2.1)
    · have hs : Prod.mk q ⁻¹' subHit f win fs s C ⊆ Function.eval (pick f (q.1, q.2.1)) ⁻¹'
          fanHit (win (q.1, q.2.1) (pick f (q.1, q.2.1))) fs s C := fun y hy => hy.2
      refine (measure_mono hs).trans ?_
      have hp := measurePreserving_eval_infinitePi (fun i => fanLaw (P910.size q.1 q.2.1 i)) (pick f (q.1, q.2.1))
      unfold P910.subsLaw
      rw [hp.measure_preimage (fanHit_measurable _ _ _ _).nullMeasurableSet]
      simp only [g, dite_eq_left h]
      exact (ih _ h.1 _ h.2).choose_spec.2 C hC
    · exact (measure_mono_null (t := ∅) (fun y hy => h hy.1) measure_empty).trans_le zero_le

end CriticalFK.P1714
