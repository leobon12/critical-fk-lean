import CriticalFK.P1230Unread
import CriticalFK.P908Good
import CriticalFK.P661Marks

/-! P1691: at every node of a fan, almost surely every entry which is still eligible and is not the target lies strictly inside of a jump. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1691
open S48 S07 P660 P1230

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The rim at a, read from the nodes on the ray. -/
def rimAt (T : TreeSpace Ω) (s0 : Option (ℝ × ℝ)) (a : List ℕ) (V : ℕ → Ω) : P908.Coord :=
  P908.rayRim (P908.toCoord (startRim s0)) a fun i => T.path (V i)

theorem rimAt_measurable (hT : IsDiskTree T) (s0 a) : Measurable (rimAt T s0 a) := (P908.measurable_rayRim _ a).comp (P908.measurable_paths hT)

/-- Place of the entry k on the rim at a. -/
def spotAt (T : TreeSpace Ω) (s0 : Option (ℝ × ℝ)) (a : List ℕ) (b : List ℕ) (k : ℕ) (x : Past Ω) : ℝ :=
  (x.2.2 b (k + 1) - (rimAt T s0 a x.1).2.2.2.1) * (rimAt T s0 a x.1).2.2.2.2

/-- The entries which are lost at a. -/
def BadAt (T : TreeSpace Ω) (s0 : Option (ℝ × ℝ)) (a : List ℕ) (b : List ℕ) (s : Side) (k : ℕ) : Set (Past Ω) :=
  ({x | (height (T.path (x.1 a.length)) s (spotAt T s0 a b k x), T.path (x.1 a.length)) ∈ Lost s} ∪
    {x | height (T.path (x.1 a.length)) s (spotAt T s0 a b k x) = 0}) ∩
    ({x | volume {h : ℝ | (h, T.path (x.1 a.length)) ∈ Lost s} = 0} ∩ {x | (rimAt T s0 a x.1).2.2.2.2 ≠ 0})

theorem badAt_measurable (hT : IsDiskTree T) (s0 a b s k) : MeasurableSet (BadAt T s0 a b s k) := by
  have hv : Measurable fun x : Past Ω => T.path (x.1 a.length) := hT.2.2.1.comp ((measurable_pi_apply _).comp measurable_fst)
  have hR : Measurable fun x : Past Ω => rimAt T s0 a x.1 := (rimAt_measurable hT s0 a).comp measurable_fst
  have hm : Measurable fun x : Past Ω => spotAt T s0 a b k x := ((measurable_mark _ _).sub hR.snd.snd.snd.fst).mul hR.snd.snd.snd.snd
  have hl : Measurable fun x : Past Ω => sidePath (T.path (x.1 a.length)) .left 0 := (P142.measurable_side .left 0).comp hv
  have hh : Measurable fun x : Past Ω => height (T.path (x.1 a.length)) s (spotAt T s0 a b k x) := by
    cases s
    · exact hl.sub hm
    · exact hm.sub hl
  exact (((hh.prodMk hv) (measurableSet_lost s)).union (hh (measurableSet_singleton 0))).inter
    ((((measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (measurableSet_lost s)).comp hv) (measurableSet_singleton 0)).inter
      (hR.snd.snd.snd.snd (measurableSet_singleton 0)).compl)

theorem height_vol {S : Set ℝ} (hS : MeasurableSet S) (h : volume S = 0) (v : CornerPath) (s : Side) : volume {t | height v s t ∈ S} = 0 := by
  cases s
  · exact ((volume.measurePreserving_sub_left (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h
  · exact ((measurePreserving_sub_right volume (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h

theorem badAt_null (s0 a b s k) : NullFor (b, k + 1) (BadAt T s0 a b s k) := by
  intro V y m
  by_cases h0 : volume {h : ℝ | (h, T.path (V a.length)) ∈ Lost s} = 0 ∧ (rimAt T s0 a V).2.2.2.2 ≠ 0
  · refine le_antisymm ((measure_mono fun t ht => ?_).trans (affine_null (height_vol
      ((measurable_prodMk_right (measurableSet_lost s)).union (measurableSet_singleton 0))
      (measure_union_null h0.1 Real.volume_singleton) (T.path (V a.length)) s) (rimAt T s0 a V).2.2.2.1 h0.2).le) bot_le
    have ht1 := ht.1
    have e : spotAt T s0 a b k (V, y, put m (b, k + 1) t) = (t - (rimAt T s0 a V).2.2.2.1) * (rimAt T s0 a V).2.2.2.2 := by
      unfold spotAt
      rw [show (V, y, put m (b, k + 1) t).2.2 b (k + 1) = t from put_same m (b, k + 1) t]
    change (height (T.path (V a.length)) s (spotAt T s0 a b k (V, y, put m (b, k + 1) t)), T.path (V a.length)) ∈ Lost s ∨
      height (T.path (V a.length)) s (spotAt T s0 a b k (V, y, put m (b, k + 1) t)) = 0 at ht1
    rw [e] at ht1
    exact ht1
  · have : {t | (V, y, put m (b, k + 1) t) ∈ BadAt T s0 a b s k} = ∅ := eq_empty_of_forall_notMem fun t ht => h0 ⟨ht.2.1, ht.2.2⟩
    rw [this, measure_empty]

theorem rimAt_eq {Φ : FanSpace T Z} {z : Z} (hp : ∀ a, P908.Plain (Φ.path z a)) (a : List ℕ) (ω0 : Ω) :
    rimAt T Φ.start a (past Φ (a ++ [0]) ω0 (a.length + 1) z).1 = P908.toCoord (Φ.rim z a) := by
  refine Eq.trans ?_ (P908.rimM_eq hp a [] _)
  refine P908.rimM_congr a [] _ fun c hc hc' => ?_
  have hl : c.length < a.length := hc.length_le.lt_of_ne fun h => hc' (hc.eq_of_length h)
  simp only [List.nil_append, past]
  rw [ite_eq_left (by omega), List.take_append_of_le_length hl.le, ← List.prefix_iff_eq_take.1 hc]
  rfl

/-- The entry k of the list at a, eligible and not the target. -/
def Left (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (k : ℕ) : Prop :=
  entryAt Φ z a k ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ∧ k ≠ firstIndex (Φ.rim z a) (fun k => entryAt Φ z a k)

theorem swallow_at {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : ∀ᵐ z ∂Φ.law, ∀ k, Left Φ z a k →
    ∀ s, height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) ≠ 0 ∧ (0 < height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) →
      height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) < sidePath (Φ.path z a) s 0 →
      Swallow (Φ.path z a) s (height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)))) := by
  have hT := h.1
  have := hT.1
  have := P488.split_prob hT
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hlen : a.length + 1 ≤ (a ++ [0]).length := by simp
  have htk : (a ++ [0]).take a.length = a := by simp
  have hac : ∀ j < a.length + 1, Φ.law.map (fun z => Φ.node z ((a ++ [0]).take j)) ≪ T.law := fun j _ => node_law h _
  have h3 : ∀ᵐ z ∂Φ.law, ∀ q : (List Line × ℕ) × Bool,
      (∀ j < a.length + 1, ¬ Reads (a ++ [0]) (ofList q.1.1) j ((ofList q.1.1 a.length).2.2.1, q.1.2 + 1)) →
      Follows Φ (a ++ [0]) ω0 (ofList q.1.1) (a.length + 1) z →
      past Φ (a ++ [0]) ω0 (a.length + 1) z ∉ BadAt T Φ.start a (ofList q.1.1 a.length).2.2.1 (if q.2 then .left else .right) q.1.2 := by
    rw [ae_all_iff]; intro q
    by_cases hr : ∀ j < a.length + 1, ¬ Reads (a ++ [0]) (ofList q.1.1) j ((ofList q.1.1 a.length).2.2.1, q.1.2 + 1)
    · filter_upwards [unread_null h (a ++ [0]) ω0 (ofList q.1.1) (a.length + 1) hlen hac hr _ (badAt_measurable hT _ _ _ _ _)
        (badAt_null _ _ _ _ _)] with z hz _ using hz
    · exact .of_forall fun z h => absurd h hr
  have h4 : ∀ᵐ z ∂Φ.law, ∀ s, volume {h : ℝ | (h, Φ.path z a) ∈ Lost s} = 0 := by
    have h5 : ∀ᵐ v ∂uniformSplitLaw 1, ∀ s, volume {h : ℝ | (h, v) ∈ Lost s} = 0 := by
      filter_upwards [lost_null .left, lost_null .right] with v h1 h2 s
      cases s
      · exact h1
      · exact h2
    rw [← (P488.path_law hT).map_eq] at h5
    exact ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((node_law h a).ae_le (ae_of_ae_map hT.2.2.1.aemeasurable h5))
  filter_upwards [h3, h4, ray_ae h (a ++ [0]) (a.length + 1) hac, P908.paths_ae h] with z h5 h9 ⟨h6, h7, h8⟩ hp k ⟨hk1, hk2⟩ s
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ (a ++ [0]) z) (a.length + 1)
  have hst := P660.state h.2.2.1 hlen h6 h7 a.length (Nat.le_succ _)
  have hb : (ofList l a.length).2.2.1 = (Φ.rim z a).birth := by
    rw [hl _ (Nat.le_succ _)]; change (Φ.rim z ((a ++ [0]).take a.length)).birth = _; rw [htk]
  have h10 := h5 ((l, k), decide (s = .left)) (fun j hj hr => ?_) (fun j hj => ?_)
  · have e : (if (((l, k), decide (s = .left)) : (List Line × ℕ) × Bool).2 then Side.left else .right) = s := by cases s <;> rfl
    rw [e] at h10
    dsimp only at h10
    rw [hb] at h10
    have hR := rimAt_eq hp a ω0
    have hsp : spotAt T Φ.start a (Φ.rim z a).birth k (past Φ (a ++ [0]) ω0 (a.length + 1) z) = (Φ.rim z a).own (entryAt Φ z a k) := by
      unfold spotAt; rw [hR]; rfl
    have hpa : T.path ((past Φ (a ++ [0]) ω0 (a.length + 1) z).1 a.length) = Φ.path z a := by
      simp only [past]; rw [ite_eq_left (Nat.lt_succ_self _), htk]; rfl
    have hrt : (rimAt T Φ.start a (past Φ (a ++ [0]) ω0 (a.length + 1) z).1).2.2.2.2 ≠ 0 := by
      rw [hR]; have := hst.rate; rw [htk] at this; exact this.ne'
    have key : ∀ q : ((height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)), Φ.path z a) ∈ Lost s ∨
        height (Φ.path z a) s ((Φ.rim z a).own (entryAt Φ z a k)) = 0), False := fun q => by
      refine h10 ⟨?_, ?_, hrt⟩
      · change (height (T.path ((past Φ (a ++ [0]) ω0 (a.length + 1) z).1 a.length)) s _, T.path ((past Φ (a ++ [0]) ω0 (a.length + 1) z).1 a.length)) ∈ Lost s ∨
          height (T.path ((past Φ (a ++ [0]) ω0 (a.length + 1) z).1 a.length)) s _ = 0
        rw [hpa, hsp]; exact q
      · change volume {h : ℝ | (h, T.path ((past Φ (a ++ [0]) ω0 (a.length + 1) z).1 a.length)) ∈ Lost s} = 0
        rw [hpa]; exact h9 s
    refine ⟨fun h0 => key (.inr h0), fun hs0 hs1 => ?_⟩
    by_contra hns
    exact key (.inl ⟨hs0, hs1, hns⟩)
  · rcases hr with hr | ⟨-, hr⟩
    · rw [hl j hj.le] at hr
      have e1 := congrArg Prod.fst hr
      have e2 := congrArg Prod.snd hr
      dsimp only at e1 e2
      rw [hb] at e1
      have e2 := Nat.succ_injective e2
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · have h11 := hst.old j hj (by rw [htk]; exact e1.symm)
        rw [htk, ← e1, ← e2] at h11
        exact h11 hk1
      · refine hk2 (e2.trans ?_)
        simp only [scriptOf, htk]; rfl
    · exact absurd (congrArg Prod.snd hr) (by simp)
  · rw [script_ask h.2.2.1 hlen h6 h7 h8 ω0 hj.le hj.le]
    exact (askOf_script T (a ++ [0]) j (fun i hi => hl i (by omega)) _).symm

/-- No place of a birth is zero. -/
theorem shift_ne {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ b k, Φ.marks z b (k + 1) + Φ.marks z b 0 ≠ 1 := by
  refine ae_all_iff.2 fun b => ae_all_iff.2 fun k => ?_
  have hS : MeasurableSet {m : List ℕ → ℕ → ℝ | m b (k + 1) + m b 0 = 1} :=
    measurableSet_eq_fun ((P661.entry_measurable b _).add (P661.entry_measurable b _)) measurable_const
  refine (P661.ae_marks h hS (P660.marks_null (b, k + 1) hS fun m => ?_)).mono fun z hz => hz
  refine measure_mono_null (t := {1 - m b 0}) (fun x hx => ?_) (P661.seed_singleton _)
  have h3 : P660.put m (b, k + 1) x b (k + 1) + P660.put m (b, k + 1) x b 0 = 1 := hx
  rw [show P660.put m (b, k + 1) x b (k + 1) = x from P660.put_same m (b, k + 1) x,
    P660.put_ne m x (e := (b, k + 1)) (fun e => by have := congrArg Prod.snd e; simp at this)] at h3
  exact eq_sub_of_add_eq h3

end CriticalFK.P1691
