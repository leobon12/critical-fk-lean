import CriticalFK.P910Hit
import CriticalFK.P910Walk
import CriticalFK.P658Probability
import CriticalFK.P800Readout

/-! P910: the branch principle: a readout which is unlikely at the root is as unlikely at every robust address. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P910
open I01 S48 P658

abbrev Rcd := S08.SideLengths × List F14.Step × ℝ × (ℕ → ℕ)
abbrev Subs := ℕ → FanInput

/-- Perimeter of the detached disk `i`, as in `FanBranch`. -/
def size (b : S08.SideLengths) (l : List F14.Step) (i : ℕ) : ℕ := if i < l.length then ((S08.childPerimeters b l)[i]?).getD 0 else 0
/-- Number of the detached disk which is the child `i`. -/
def pickOf (b : S08.SideLengths) (l : List F14.Step) (i : ℕ) : ℕ := sel ((S08.childPerimeters b l).take l.length) i

def subsLaw (b : S08.SideLengths) (l : List F14.Step) : Measure Subs := Measure.infinitePi fun i => fanLaw (size b l i)

instance fan_prob (k : ℕ) : IsProbabilityMeasure (fanLaw k) := by
  have : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩
  have : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have hm : Measurable (Sigma.mk k : S03.Disk k → S08.Filling) := measurable_of_countable _
  have : IsProbabilityMeasure ((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  unfold fanLaw; infer_instance

instance subs_prob (b l) : IsProbabilityMeasure (subsLaw b l) := by unfold subsLaw; infer_instance

theorem kernel_measurable : Measurable fun q : Rcd => (subsLaw q.1 q.2.1).map (Prod.mk q) := by
  have hm : Measurable (fun p : Rcd × (S08.SideLengths × List F14.Step) => (subsLaw p.2.1 p.2.2).map (Prod.mk p.1)) :=
    measurable_from_prod_countable_left fun q => Measurable.map_prodMk_left (ν := subsLaw q.1 q.2)
  exact hm.comp (measurable_id.prodMk (measurable_fst.prodMk measurable_snd.fst))

/-- The event for the sub-fan which contains the address: a hit, or a disk of the wrong perimeter (which is impossible). -/
def subHit (win : S08.SideLengths × List F14.Step → ℕ → Window) (i : ℕ) (a : List ℕ) (m : ℕ) (S : Set Look) : Set (Rcd × Subs) :=
  {p | 0 < size p.1.1 p.1.2.1 (pickOf p.1.1 p.1.2.1 i) ∧
    (p.2 (pickOf p.1.1 p.1.2.1 i) ∈ hit (win (p.1.1, p.1.2.1) (pickOf p.1.1 p.1.2.1 i)) a m S ∨ (p.2 (pickOf p.1.1 p.1.2.1 i)).1.1 = 0)}

theorem perimeter_measurable (n : ℕ) : MeasurableSet {x : FanInput | x.1.1 = n} :=
  measurable_fst (MeasurableSet.of_discrete (s := {D : S08.Filling | D.1 = n}))

theorem subHit_measurable (win i a m S) : MeasurableSet (subHit win i a m S) := by
  have e : subHit win i a m S = ⋃ q : S08.SideLengths × List F14.Step, {p : Rcd × Subs | (p.1.1, p.1.2.1) = q} ∩
      ({_p : Rcd × Subs | 0 < size q.1 q.2 (pickOf q.1 q.2 i)} ∩
        {p : Rcd × Subs | p.2 (pickOf q.1 q.2 i) ∈ hit (win q (pickOf q.1 q.2 i)) a m S ∪ {x | x.1.1 = 0}}) := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(p.1.1, p.1.2.1), rfl, h1, h2⟩
    · rintro ⟨q, h, h1, h2⟩
      have h' : (p.1.1, p.1.2.1) = q := h
      subst h'
      exact ⟨h1, h2⟩
  rw [e]
  refine .iUnion fun q => .inter ?_ (.inter (.const _) ?_)
  · exact (measurable_fst.fst.prodMk measurable_fst.snd.fst) (MeasurableSet.of_discrete (s := {q}))
  · exact ((measurable_pi_apply _).comp measurable_snd) ((hit_measurable _ _ _ _).union (perimeter_measurable 0))

theorem subHit_le {win i a m S} {η : ℝ≥0∞} (h : ∀ k w, fanLaw k (hit w a m S) ≤ η) (μ : Measure Rcd) [IsProbabilityMeasure μ] :
    (μ.bind fun q : Rcd => (subsLaw q.1 q.2.1).map (Prod.mk q)) (subHit win i a m S) ≤ η := by
  have hG := subHit_measurable win i a m S
  rw [Measure.bind_apply hG kernel_measurable.aemeasurable]
  refine (lintegral_mono (g := fun _ => η) fun q => ?_).trans (by simp)
  rw [Measure.map_apply measurable_prodMk_left hG]
  set e := pickOf q.1 q.2.1 i with he
  by_cases hn : 0 < size q.1 q.2.1 e
  · have hs : Prod.mk q ⁻¹' subHit win i a m S ⊆ Function.eval e ⁻¹' (hit (win (q.1, q.2.1) e) a m S ∪ {x | x.1.1 = 0}) :=
      fun y hy => hy.2
    have hp := measurePreserving_eval_infinitePi (fun i => fanLaw (size q.1 q.2.1 i)) e
    refine (measure_mono hs).trans ?_
    unfold subsLaw
    rw [hp.measure_preimage ((hit_measurable _ _ _ _).union (perimeter_measurable 0)).nullMeasurableSet]
    refine (measure_union_le _ _).trans ?_
    have h0 : fanLaw (size q.1 q.2.1 e) {x | x.1.1 = 0} = 0 := by
      refine measure_mono_null (fun x (hx : x.1.1 = 0) => ?_) (ae_iff.1 (fanLaw_perimeter (size q.1 q.2.1 e)))
      change ¬ x.1.1 = _
      omega
    rw [h0, add_zero]
    exact h _ _
  · refine (measure_mono_null (t := ∅) (fun y hy => hn hy.1) measure_empty).trans_le zero_le

/-- Split and word give the perimeters of the detached disks. -/
theorem cut_eq {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hne : callerTrace x c ≠ []) :
    (S08.childPerimeters (callerSplit x c) (callerSteps x c)).take (callerSteps x c).length = cut x c := by
  have ht : (c.target x).isSome := by
    by_contra h
    exact hne (trace_nil (Option.not_isSome_iff_eq_none.1 h))
  obtain ⟨r, hr⟩ := caller_perimeters c ht
  rw [hr, steps_length, List.take_left' (by simp)]
  rfl

theorem size_eq {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {e : ℕ} {ev}
    (h : (callerTrace x c)[e]? = some ev) : size (callerSplit x c) (callerSteps x c) e = ev.child.filling.1 := by
  have hne : callerTrace x c ≠ [] := by intro h0; rw [h0] at h; simp at h
  have hl := (List.getElem?_eq_some_iff.1 h).1
  unfold size
  rw [ite_eq_left (by rw [steps_length]; exact hl)]
  have h1 := congrArg (fun l : List ℕ => l[e]?) (cut_eq hne)
  beta_reduce at h1
  rw [List.getElem?_take_of_lt (by rw [steps_length]; exact hl)] at h1
  rw [h1, cut, List.getElem?_map, h]
  rfl

/-- One generation, for a valid window. -/
theorem branch_step {win : Window → S08.SideLengths × List F14.Step → ℕ → Window} {k : ℕ} {w : Window} {S : Set Look} {η : ℝ≥0∞}
    {i : ℕ} {a : List ℕ} {m : ℕ} (hm : a ≠ [] → 1 ≤ m) (ih : ∀ k w, fanLaw k (hit w a m S) ≤ η)
    (hB : ∃ Q : Measure (FanInput × (ℕ → FanInput)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = fanLaw k ∧
        Q.map (fun v => (rootRecord w v.1, v.2)) = (Q.map fun v => rootRecord w v.1).bind (fun q => (subsLaw q.1 q.2.1).map (Prod.mk q)) ∧
        ∀ᵐ v ∂Q, ∃ J, joinedDisk v.1.1.2 = some J ∧
          ∀ i ev, (callerTrace (seeded J v.1.2) (startCaller J v.1.2 w))[i]? = some ev → 0 < ev.child.filling.1 →
            ∃ J', joinedDisk (v.2 i).1.2 = some J' ∧
              Copies (seeded J v.1.2) (seeded J' (v.2 i).2) (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev)
                (startCaller J' (v.2 i).2 (win w ((rootRecord w v.1).1, (rootRecord w v.1).2.1) i))) :
    fanLaw k (hit w (i :: a) (m + 1) S) ≤ η := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := hB
  have hr : Measurable fun v : FanInput × Subs => rootRecord w v.1 := (P800.rootRecord_measurable w).comp measurable_fst
  have : IsProbabilityMeasure (Q.map fun v => rootRecord w v.1) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hQ
  rw [← h1, Measure.map_apply measurable_fst (hit_measurable _ _ _ _)]
  refine (measure_mono_ae (t := (fun v => (rootRecord w v.1, v.2)) ⁻¹' subHit (win w) i a m S) ?_).trans
    ((le_of_eq ?_).trans (subHit_le (win := win w) (i := i) ih (Q.map fun v => rootRecord w v.1)))
  · filter_upwards [h3] with v hv hh
    obtain ⟨J, hJ, hc⟩ := hv
    obtain ⟨J1, hJ1, c, g1, g2, g3⟩ := (hh : v.1 ∈ hit w (i :: a) (m + 1) S)
    obtain rfl := Option.some.inj (hJ.symm.trans hJ1)
    have hrec1 : (rootRecord w v.1).1 = callerSplit (seeded J v.1.2) (startCaller J v.1.2 w) := by
      simp only [rootRecord, hJ]
    have hrec2 : (rootRecord w v.1).2.1 = callerSteps (seeded J v.1.2) (startCaller J v.1.2 w) := by
      simp only [rootRecord, hJ]
    set r := startCaller J v.1.2 w with hrdef
    set e := sel (cut (seeded J v.1.2) r) i with he
    -- the detached disk
    have hev : ∃ ev, (callerTrace (seeded J v.1.2) r)[e]? = some ev ∧ 0 < ev.child.filling.1 := by
      obtain ⟨p, d, d', q1, q2, q3, -, q5⟩ := g2 [] i (by simp)
      obtain rfl : startCaller J v.1.2 w = p := Option.some.inj q1
      have k2 := (descend_snoc (seeded J v.1.2) q1 i).symm.trans q2
      have k3 := (descend_snoc (seeded J v.1.2) q1 (i + (m + 1))).symm.trans q3
      obtain ⟨ev, h4, rfl⟩ := large_child (by omega) k2 k3 q5
      have h5 : 0 < (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev).disk.filling.1 := (Nat.zero_le _).trans_lt q5
      rw [detached_disk] at h5
      exact ⟨ev, h4, h5⟩
    obtain ⟨ev, h4, h5⟩ := hev
    have hne : callerTrace (seeded J v.1.2) r ≠ [] := by intro h0; rw [h0] at h4; simp at h4
    have hpick : pickOf (rootRecord w v.1).1 (rootRecord w v.1).2.1 i = e := by
      rw [pickOf, hrec1, hrec2, cut_eq hne]
    change 0 < size (rootRecord w v.1).1 (rootRecord w v.1).2.1 (pickOf _ _ i) ∧ (v.2 (pickOf _ _ i) ∈ _ ∨ (v.2 (pickOf _ _ i)).1.1 = 0)
    rw [hpick]
    refine ⟨by rw [hrec1, hrec2, size_eq h4]; exact h5, ?_⟩
    by_cases h0 : (v.2 e).1.1 = 0
    · exact Or.inr h0
    left
    obtain ⟨J', hJ', hcop⟩ := hc e ev h4 h5
    obtain ⟨ev', h6, -, h7⟩ := descend_hit (J' := J') (u' := (v.2 e).2)
      (w' := win w ((rootRecord w v.1).1, (rootRecord w v.1).2.1) e) hm g1 g2
    obtain rfl := Option.some.inj (h4.symm.trans h6)
    obtain ⟨c', h8, h9, h10⟩ := h7 hcop (Nat.pos_of_ne_zero h0)
    exact ⟨J', hJ', c', h8, h9, by rw [h10]; exact g3⟩
  · rw [← h2, Measure.map_apply (hr.prodMk measurable_snd) (subHit_measurable _ _ _ _ _)]

/-- Only the start caller counts. -/
theorem hit_window {x : FanInput} {w w' : Window} {a m S} (h : ∀ J : JoinedDisk x.1.1 x.1.2, startCaller J x.2 w = startCaller J x.2 w')
    (hx : x ∈ hit w a m S) : x ∈ hit w' a m S := by
  obtain ⟨J, hJ, c, h1, h2, h3⟩ := hx
  have e : ∀ b, fanFrom J x.2 w b = fanFrom J x.2 w' b := fun b => by unfold fanFrom; rw [h J]
  refine ⟨J, hJ, c, (e a).symm.trans h1, fun b i hb => ?_, h3⟩
  obtain ⟨p, c, c', k1, k2, k3, k4⟩ := h2 b i hb
  exact ⟨p, c, c', (e _).symm.trans k1, (e _).symm.trans k2, (e _).symm.trans k3, k4⟩

/-- A caller with two children has a target. -/
theorem hit_target {x : FanInput} {w : Window} {i a m S} (hx : x ∈ hit w (i :: a) (m + 1) S) :
    ∃ J : JoinedDisk x.1.1 x.1.2, ((startCaller J x.2 w).target (seeded J x.2)).isSome := by
  obtain ⟨J, -, c, -, h2, -⟩ := hx
  obtain ⟨p, d, d', q1, -, q3, -⟩ := h2 [] i (by simp)
  obtain rfl : startCaller J x.2 w = p := Option.some.inj q1
  refine ⟨J, ?_⟩
  by_contra hn
  have hn' := Option.not_isSome_iff_eq_none.1 hn
  have k3 := (descend_snoc (seeded J x.2) q1 (i + (m + 1))).symm.trans q3
  rw [children_eq, trace_nil hn'] at k3
  simp [terminalCaller, hn'] at k3

/-- The window can be cut at the perimeter; a window without a target gives no hit. -/
theorem valid_window {x : FanInput} {w : Window} {i a m S} (hx : x ∈ hit w (i :: a) (m + 1) S) :
    2 ≤ x.1.1 ∧ ∀ p, w = some p → p.1 < min p.2 x.1.1 ∧ 2 ≤ p.2 := by
  obtain ⟨J, hJ⟩ := hit_target hx
  have hv := P656.fan_valid x.1 J x.2 w [] rfl
  have h2 := P656.target_perimeter hv hJ
  have hfill : (startCaller J x.2 w).disk.filling = x.1 := root_filling (J := J) rfl
  rw [hfill] at h2
  refine ⟨h2, ?_⟩
  rintro ⟨p1, p2⟩ rfl
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hJ
  obtain ⟨h3, h4⟩ := P656.target_spec ht
  have h3' : t ∈ (J.interior.boundary.take p2).drop p1 := h3
  have h4' : t ≠ J.interior.boundary[0]?.getD 0 := h4
  have hlen : J.interior.boundary.length = x.1.1 := P656.boundary_length _
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h3'
  rw [List.length_drop, List.length_take, hlen] at hn
  refine ⟨by change p1 < min p2 x.1.1; omega, ?_⟩
  change 2 ≤ p2
  by_contra h5
  have h6 : p1 + n = 0 := by omega
  rw [List.getElem_drop, List.getElem_take] at he
  refine h4' ?_
  rw [← he, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some]
  simp only [h6]

/-- **The branch principle.** -/
theorem Branching_of (hB : FanBranch) : Branching := by
  intro S η h0
  obtain ⟨win, hwin⟩ := hB
  have key : ∀ (a : List ℕ) (m : ℕ), a.length ≤ m → ∀ k w, fanLaw k (hit w a m S) ≤ η := by
    intro a
    induction a with
    | nil =>
      intro m _ k w
      refine (measure_mono ?_).trans (h0 k w)
      rintro x ⟨J, hJ, c, h1, -, h3⟩
      exact ⟨J, hJ, c, h1, fun b i hb => by simp at hb, h3⟩
    | cons i a ih =>
      intro m hm k w
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
      have hm' : a.length ≤ m := by simpa using hm
      have hne : a ≠ [] → 1 ≤ m := fun h => (List.length_pos_iff.2 h).trans_le hm'
      have step (w' : Window) (hk : 2 ≤ k) (hw : ∀ p, w' = some p → p.1 < p.2 ∧ p.2 ≤ k ∧ 2 ≤ p.2) :
          fanLaw k (hit w' (i :: a) (m + 1) S) ≤ η := by
        obtain ⟨-, Q, q1, q2, -, q3, q4⟩ := hwin k hk w' hw
        refine branch_step (win := win) hne (ih m hm') ⟨Q, q1, q2, q3, ?_⟩
        filter_upwards [q4] with v ⟨J, hJ, hv⟩
        refine ⟨J, hJ, fun i ev h1 h2 => ?_⟩
        obtain ⟨J', hJ', φ, hφ⟩ := hv i ev h1 h2
        exact ⟨J', hJ', φ, fun a c' h3 h4 => (hφ a c' h3 h4).imp fun c hc => ⟨hc.1, hc.2.1⟩⟩
      by_cases hk : 2 ≤ k
      swap
      · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
        intro x hx (he : x.1.1 = k)
        exact hk (he ▸ (valid_window hx).1)
      cases w with
      | none => exact step none hk (by simp)
      | some p =>
        obtain ⟨p1, p2⟩ := p
        by_cases hp : p1 < min p2 k ∧ 2 ≤ p2
        · refine (measure_mono_ae ?_).trans (step (some (p1, min p2 k)) hk ?_)
          · filter_upwards [fanLaw_perimeter k] with x hx hh
            refine hit_window (fun J => ?_) (hh : x ∈ hit (some (p1, p2)) (i :: a) (m + 1) S)
            have hlen : J.interior.boundary.length = k := (P656.boundary_length _).trans hx
            have : J.interior.boundary.take p2 = J.interior.boundary.take (min p2 k) := by
              rw [← hlen, List.take_eq_take_min]
            simp only [startCaller, this]
          · intro p hp'
            obtain rfl := Option.some.inj hp'
            exact ⟨hp.1, min_le_right _ _, le_min hp.2 hk⟩
        · refine (le_of_eq (measure_mono_null ?_ (ae_iff.1 (fanLaw_perimeter k)))).trans zero_le
          intro x hx (he : x.1.1 = k)
          exact hp (he ▸ (valid_window hx).2 (p1, p2) rfl)
  exact fun k w a => key a a.length le_rfl k w

#print axioms Branching_of
end CriticalFK.P910
