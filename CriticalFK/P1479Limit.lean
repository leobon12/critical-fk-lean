import CriticalFK.P1230Null
import CriticalFK.P1378Rim
import CriticalFK.P1232Kid

/-! P1479: at almost every sample of the fan, each eligible entry of a list which is not the target of its node is passed by a jump of this
node; so it goes on in a negative child, and after finitely many children it is the target. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1479
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The height of a place on the rim, on the side `s`. -/
def high (v : CornerPath) (s : Side) (p : ℝ) : ℝ :=
  match s with | .left => sidePath v .left 0 - p | .right => p - sidePath v .left 0

theorem high_null {S : Set ℝ} (hS : MeasurableSet S) (h : volume S = 0) (v : CornerPath) (s : Side) :
    volume {p | high v s p ∈ S} = 0 := by
  cases s
  · exact ((volume.measurePreserving_sub_left (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h
  · exact ((measurePreserving_sub_right volume (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h

/-- The entry `(b, k + 1)` has a lost height at the node `d` of the script `t`. -/
def Bad (T : TreeSpace Ω) (t : ℕ → Line) (d : ℕ) (s : Side) (b : List ℕ) (k : ℕ) : Set (Past Ω) :=
  {x | (frame T t x.1 d).2 ≠ 0} ∩
  ({x | (high (T.path (x.1 d)) s ((x.2.2 b (k + 1) - (frame T t x.1 d).1) * (frame T t x.1 d).2), T.path (x.1 d)) ∈ P1230.Lost s} ∩
    {x | volume {h : ℝ | (h, T.path (x.1 d)) ∈ P1230.Lost s} = 0})

theorem measurableSet_bad (hT : IsDiskTree T) (t : ℕ → Line) (d : ℕ) (s : Side) (b : List ℕ) (k : ℕ) :
    MeasurableSet (Bad T t d s b k) := by
  have hv : Measurable fun x : Past Ω => T.path (x.1 d) := hT.2.2.1.comp ((measurable_pi_apply d).comp measurable_fst)
  have hf : Measurable fun x : Past Ω => frame T t x.1 d := (measurable_frame hT t d).comp measurable_fst
  have hm : Measurable fun x : Past Ω => (x.2.2 b (k + 1) - (frame T t x.1 d).1) * (frame T t x.1 d).2 :=
    ((measurable_mark _ _).sub hf.fst).mul hf.snd
  have hl : Measurable fun x : Past Ω => sidePath (T.path (x.1 d)) .left 0 := (P142.measurable_side .left 0).comp hv
  have hh : Measurable fun x : Past Ω => high (T.path (x.1 d)) s ((x.2.2 b (k + 1) - (frame T t x.1 d).1) * (frame T t x.1 d).2) := by
    cases s
    · exact hl.sub hm
    · exact hm.sub hl
  exact (hf.snd (measurableSet_singleton 0)).compl.inter (((hh.prodMk hv) (P1230.measurableSet_lost s)).inter
    (((measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (P1230.measurableSet_lost s)).comp hv) (measurableSet_singleton 0)))

theorem bad_null (t : ℕ → Line) (d : ℕ) (s : Side) (b : List ℕ) (k : ℕ) : NullFor (b, k + 1) (Bad T t d s b k) := by
  intro V y m
  by_cases h0 : (frame T t V d).2 ≠ 0 ∧ volume {h : ℝ | (h, T.path (V d)) ∈ P1230.Lost s} = 0
  · refine measure_mono_null (fun r hr => ?_) (affine_null (high_null
      (measurable_prodMk_right (P1230.measurableSet_lost s)) h0.2 (T.path (V d)) s) (frame T t V d).1 h0.1)
    have h1 := hr.2.1
    change (high (T.path (V d)) s ((put m (b, k + 1) r b (k + 1) - (frame T t V d).1) * (frame T t V d).2), T.path (V d)) ∈
      P1230.Lost s at h1
    rw [put_same m (b, k + 1) r] at h1
    exact h1
  · have : {r | (V, y, put m (b, k + 1) r) ∈ Bad T t d s b k} = ∅ :=
      eq_empty_of_forall_notMem fun r hr => h0 ⟨hr.1, hr.2.2⟩
    rw [this, measure_empty]

/-- The entry `k` of the list which is read at `a`. -/
abbrev entry (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (k : ℕ) : ℝ := Φ.marks z (Φ.rim z a).birth (k + 1)

/-- **An eligible entry which is not the target is passed by a jump.** -/
def Passed (Φ : FanSpace T Z) (z : Z) : Prop :=
  ∀ a k, entry Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi → k ≠ firstIndex (Φ.rim z a) (entry Φ z a) →
    ∃ s h, (Φ.rim z a).own (entry Φ z a k) = P1378.seat (Φ.path z a) s h ∧ P1230.Swallow (Φ.path z a) s h

theorem lost_ae {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, ∀ a s, volume {h : ℝ | (h, Φ.path z a) ∈ P1230.Lost s} = 0 := by
  have hT := h.1
  have hq : IsProbabilityMeasure (uniformSplitLaw 1) := P488.split_prob hT
  have h5 : ∀ᵐ v ∂uniformSplitLaw 1, ∀ s, volume {h : ℝ | (h, v) ∈ P1230.Lost s} = 0 := by
    filter_upwards [P1230.lost_null .left, P1230.lost_null .right] with v h1 h2 s
    cases s
    · exact h1
    · exact h2
  rw [← (P488.path_law hT).map_eq] at h5
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le (ae_of_ae_map hT.2.2.1.aemeasurable h5))

theorem passed_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Passed Φ z := by
  have hT := h.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  refine ae_all_iff.2 fun a => ?_
  set r := a ++ [0] with hrd
  set d := a.length with hd
  have hrt : r.take d = a := by simp [hrd, hd]
  have hrl : d + 1 ≤ r.length := by simp [hrd, hd]
  have hac : ∀ j < d + 1, Φ.law.map (fun z => Φ.node z (r.take j)) ≪ T.law := fun j _ => node_law h _
  have h3 : ∀ᵐ z ∂Φ.law, ∀ q : (List Line × List ℕ × ℕ) × Bool,
      (∀ j < d + 1, ¬ Reads r (ofList q.1.1) j (q.1.2.1, q.1.2.2 + 1)) → Follows Φ r ω0 (ofList q.1.1) (d + 1) z →
        past Φ r ω0 (d + 1) z ∉ Bad T (ofList q.1.1) d (if q.2 then .left else .right) q.1.2.1 q.1.2.2 := by
    rw [ae_all_iff]; intro q
    by_cases hr : ∀ j < d + 1, ¬ Reads r (ofList q.1.1) j (q.1.2.1, q.1.2.2 + 1)
    · filter_upwards [unread_null h r ω0 (ofList q.1.1) (d + 1) hrl hac hr _
        (measurableSet_bad hT _ _ _ _ _) (bad_null _ _ _ _ _)] with z hz _ using hz
    · exact Eventually.of_forall fun z h => absurd h hr
  filter_upwards [h3, lost_ae h, ray_ae h r (d + 1) hac, P661.side_good P661.fanNodes h] with z h5 h9 h678 hgg k hk hne
  obtain ⟨h6, h7, h8⟩ := h678
  have hg := hgg.1
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ r z) (d + 1)
  have hst := state h.2.2.1 hrl h6 h7 d (by omega)
  have ham := aim h7 r d
  have e1 : frame T (ofList l) (past Φ r ω0 (d + 1) z).1 d = ((Φ.rim z a).origin, (Φ.rim z a).rate) := by
    rw [frame_script T _ d (fun i hi => hl i (by omega))]
    refine (frame_congr T _ d fun i hi => ?_).trans (by rw [hst.frame, hrt])
    exact ite_eq_left (show i < d + 1 by omega)
  have e2 : (past Φ r ω0 (d + 1) z).1 d = Φ.node z a := by simp [past, hrt]
  have hin := hst.inside
  have hrate := hst.rate
  have hold := hst.old
  rw [hrt] at hin hrate hold
  have hdn : (scriptOf Φ r z d).2.2.1 = (Φ.rim z a).birth ∧ (scriptOf Φ r z d).2.2.2 = firstIndex (Φ.rim z a) (entry Φ z a) := by
    unfold scriptOf entry; simp only [hrt, and_self]
  have hread : ∀ j < d + 1, ¬ Reads r (ofList l) j ((Φ.rim z a).birth, k + 1) := by
    intro j hj hr
    rcases hr with hr | ⟨-, hr⟩
    · rw [hl j (by omega)] at hr
      have g1 := congrArg Prod.fst hr
      have g2 := congrArg Prod.snd hr
      dsimp only at g1 g2
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · refine hold j hj g1.symm ?_
        rw [← g1, ← g2]; exact hk
      · exact hne (Nat.succ_injective (g2.trans (by rw [hdn.2])))
    · exact absurd (congrArg Prod.snd hr) (by simp)
  have hfol : Follows Φ r ω0 (ofList l) (d + 1) z := fun j hj => by
    rw [script_ask h.2.2.1 hrl h6 h7 h8 ω0 hj.le hj.le]
    exact (askOf_script T r j (fun i hi => hl i (by omega)) _).symm
  have hs : ∀ s, (high (Φ.path z a) s ((Φ.rim z a).own (entry Φ z a k)), Φ.path z a) ∉ P1230.Lost s := by
    intro s hb
    have h10 := h5 ((l, (Φ.rim z a).birth, k), decide (s = .left)) hread hfol
    have e : (if (((l, (Φ.rim z a).birth, k), decide (s = .left)) : (List Line × List ℕ × ℕ) × Bool).2 then Side.left else .right) = s := by
      cases s <;> rfl
    rw [e] at h10
    refine h10 ⟨?_, ?_, ?_⟩
    · change (frame T (ofList l) (past Φ r ω0 (d + 1) z).1 d).2 ≠ 0
      rw [e1]; exact hrate.ne'
    · change (high (T.path ((past Φ r ω0 (d + 1) z).1 d)) s ((Φ.marks z (Φ.rim z a).birth (k + 1) - (frame T (ofList l) (past Φ r ω0 (d + 1) z).1 d).1) *
        (frame T (ofList l) (past Φ r ω0 (d + 1) z).1 d).2), T.path ((past Φ r ω0 (d + 1) z).1 d)) ∈ P1230.Lost s
      rw [e1, e2]; exact hb
    · change volume {h : ℝ | (h, T.path ((past Φ r ω0 (d + 1) z).1 d)) ∈ P1230.Lost s} = 0
      rw [e2]; exact h9 a s
  -- the target sits at another place
  have ht : sidePath (Φ.path z a) .left 0 = (Φ.rim z a).own (entry Φ z a (firstIndex (Φ.rim z a) (entry Φ z a))) := by
    have := ham.2
    rw [hdn.1, hdn.2, hrt] at this; exact this
  have hq := hin _ hk
  have hone : sidePath (Φ.path z a) .left 0 + sidePath (Φ.path z a) .right 0 = 1 := hg.one a
  have hq' : (Φ.rim z a).own (entry Φ z a k) ≠ sidePath (Φ.path z a) .left 0 := by
    intro he
    rw [ht] at he
    unfold Rim.own at he
    have := mul_right_cancel₀ hrate.ne' he
    have := hg.marks.2 _ (sub_left_injective this)
    omega
  rcases lt_or_gt_of_ne hq' with hc | hc
  · refine ⟨.left, high (Φ.path z a) .left ((Φ.rim z a).own (entry Φ z a k)), by simp [P1378.seat, high], ?_⟩
    by_contra hn
    refine hs .left ⟨?_, ?_, hn⟩
    · change 0 < _ - _; linarith
    · change _ - _ < _; linarith [hq.1]
  · refine ⟨.right, high (Φ.path z a) .right ((Φ.rim z a).own (entry Φ z a k)), by simp [P1378.seat, high], ?_⟩
    by_contra hn
    refine hs .right ⟨?_, ?_, hn⟩
    · change 0 < _ - _; linarith
    · change _ - _ < _; linarith [hq.2]

/-- One step down: some child keeps the entry. -/
theorem keep_step {R : Rim} (hR : P1378.Inside R) {v : CornerPath} (hv : CornerRegular v)
    (ho : ∀ n, (jumpEnumeration v n).isSome → ∃ i, bySize v i = n) {p : ℝ} (hp : p ∈ Ioo R.lo R.hi)
    (hs : ∃ s h, R.own p = P1378.seat v s h ∧ P1230.Swallow v s h) :
    ∃ i, ∀ b, (R.child v i b).birth = R.birth ∧ P1378.Inside (R.child v i b) ∧ p ∈ Ioo (R.child v i b).lo (R.child v i b).hi := by
  have hnn : ∀ a t, 0 ≤ sidePath v a t := (pathGood_of hv).1
  obtain ⟨a, h, hh, n, hn, hs, h3, h4⟩ := hs
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hn
  have ej : jumpAt v n = j := by simp [jumpAt, hj]
  have hJ : IsJump v j := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
  rw [ej] at hs h3 h4
  subst hs
  rw [← P908.lowest_eq hnn _ hJ.1] at h4
  obtain ⟨i, hi⟩ := ho n hn
  refine ⟨i, fun b => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := P1378.pass_window hR hv hJ.1 hp h3 h4 hh b
  have e : R.child v i b = R.pass v j.1 j.2 b := by
    unfold Rim.child
    rw [hi, hj]
    exact ite_eq_right (not_lt.2 c1.le)
  rw [e]
  exact ⟨c2, c3, c4⟩

/-- What is used of one sample. -/
structure Routed (Φ : FanSpace T Z) (z : Z) : Prop where
  side : P661.GoodSide Φ z
  step : ∀ a, GoodStep T (Φ.node z a)
  onto : Onto Φ z
  aims : Aims Φ z
  passed : Passed Φ z

theorem routed_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Routed Φ z := by
  filter_upwards [P661.side_good P661.fanNodes h, onto_ae h, h.2.2.2.2.2.2.2.2.1, passed_ae h] with z a1 a2 a3 a4
  exact ⟨a1.1, a1.2, a2, a3, a4⟩

/-- The entry `n` of the list `b` is still eligible at `a`. -/
def Open (Φ : FanSpace T Z) (z : Z) (b : List ℕ) (n : ℕ) (a : List ℕ) : Prop :=
  (Φ.rim z a).birth = b ∧ Φ.marks z b (n + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi

/-- **The route of one entry**: through finitely many children, until it is the first eligible one. -/
theorem route {Φ : FanSpace T Z} {z : Z} (hz : Routed Φ z) {b : List ℕ} (n : ℕ) : ∀ (m : ℕ) (a : List ℕ), P1378.Inside (Φ.rim z a) →
    Open Φ z b n a → (∀ i < n, m + i < n → ¬ Open Φ z b i a) →
    ∃ c, (∀ e, e <+: c → Open Φ z b n (a ++ e)) ∧ ∀ i < n, ¬ Open Φ z b i (a ++ c) := by
  intro m
  induction m with
  | zero =>
    intro a _ h1 h2
    refine ⟨[], fun e he => ?_, fun i hi => ?_⟩
    · rw [List.prefix_nil.1 he, List.append_nil]; exact h1
    · rw [List.append_nil]; exact h2 i hi (by omega)
  | succ m ih =>
    intro a hR h1 h2
    by_cases hall : ∀ i < n, ¬ Open Φ z b i a
    · refine ⟨[], fun e he => ?_, fun i hi => ?_⟩
      · rw [List.prefix_nil.1 he, List.append_nil]; exact h1
      · rw [List.append_nil]; exact hall i hi
    push Not at hall
    obtain ⟨i₀, hi₀, hop⟩ := hall
    obtain ⟨hb, h1'⟩ := h1
    have hex : ∃ j, entry Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := ⟨n, by unfold entry; rw [hb]; exact h1'⟩
    have hf := first_spec hex
    set f := firstIndex (Φ.rim z a) (entry Φ z a) with hfd
    have hfe : f = Nat.find hex := by rw [hfd]; unfold firstIndex; rw [dite_eq_left hex]
    have hfi : f ≤ i₀ := by rw [hfe]; exact Nat.find_min' hex (by unfold entry; rw [hb]; exact hop.2)
    have hfo : Open Φ z b f a := ⟨hb, by have := Nat.find_spec hex; rw [← hfe] at this; unfold entry at this; rwa [hb] at this⟩
    obtain ⟨i, hi⟩ := keep_step hR (hz.side.regular a) (hz.onto a) (p := entry Φ z a n) (by unfold entry; rw [hb]; exact h1')
      (hz.passed a n (by unfold entry; rw [hb]; exact h1') (by omega))
    obtain ⟨k1, k2, k3⟩ := hi (a ++ [i])
    rw [← rim_snoc] at k1 k2 k3
    have hnew : Open Φ z b n (a ++ [i]) := ⟨k1.trans hb, by unfold entry at k3; rwa [hb] at k3⟩
    -- the old target is gone, and the window is smaller
    obtain ⟨u, hu, hu'⟩ := hz.aims a
    have hue : u = entry Φ z a f := first_unique hu hf
    have hsub : Ioo (Φ.rim z (a ++ [i])).lo (Φ.rim z (a ++ [i])).hi ⊆ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ∧
        u ∉ Ioo (Φ.rim z (a ++ [i])).lo (Φ.rim z (a ++ [i])).hi := by
      rcases child_step (R := Φ.rim z a) (v := Φ.path z a) hR.1 (hz.step a).2.1 ((hz.step a).2.2 i) (b := a ++ [i]) hu' with h | ⟨j, -, -, -, -, -, h5, h6, -⟩
      · exfalso
        rw [rim_snoc, h] at k1
        have hl : (Φ.rim z a).birth.length ≤ a.length := by
          have := state_len hz a
          exact this
        rw [← k1] at hl
        simp [Rim.whole] at hl
      · rw [rim_snoc]; exact ⟨h5, h6⟩
    obtain ⟨c, c1, c2⟩ := ih (a ++ [i]) k2 hnew fun i' hi' hm ho => by
      have hoa : Open Φ z b i' a := ⟨hb, hsub.1 ho.2⟩
      by_cases h3 : m + 1 + i' < n
      · exact h2 i' hi' h3 hoa
      · -- then `i'` is the last possible index, and it is the first eligible one
        have h4 : i' ≤ f := by
          by_contra h4
          exact h2 f (by omega) (by omega) hfo
        have h5 : f ≤ i' := by rw [hfe]; exact Nat.find_min' hex (by unfold entry; rw [hb]; exact hoa.2)
        obtain rfl : i' = f := le_antisymm h4 h5
        refine hsub.2 ?_
        rw [hue]; unfold entry; rw [hb]; exact ho.2
    refine ⟨i :: c, fun e he => ?_, fun i' hi' => ?_⟩
    · rcases List.prefix_cons_iff.1 he with rfl | ⟨e', rfl, he'⟩
      · rw [List.append_nil]; exact ⟨hb, h1'⟩
      · simpa using c1 e' he'
    · simpa using c2 i' hi'
where
  state_len {Φ : FanSpace T Z} {z : Z} (_ : Routed Φ z) (a : List ℕ) : (Φ.rim z a).birth.length ≤ a.length := by
    induction a using List.reverseRecOn with
    | nil =>
      change (startRim Φ.start).birth.length ≤ 0
      cases Φ.start <;> simp [startRim, Rim.whole]
    | append_singleton a i ih =>
      rw [rim_snoc]
      rcases P1232.child_window (Φ.rim z a) (Φ.path z a) i (a ++ [i]) with h | ⟨h, -⟩
      · rw [h]; exact le_rfl
      · rw [h]; exact ih.trans (by simp)

end CriticalFK.P1479
#print axioms CriticalFK.P1479.passed_ae
#print axioms CriticalFK.P1479.route
