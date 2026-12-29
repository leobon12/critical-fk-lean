import CriticalFK.P1230Null
import CriticalFK.P1230Kid

/-! P1230: almost surely every entry of the root list, except the target, lies strictly inside of a jump. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem height_null {S : Set ℝ} (hS : MeasurableSet S) (h : volume S = 0) (v : CornerPath) (s : Side) :
    I01.seedLaw {t | height v s t ∈ S} = 0 := by
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) bot_le
  cases s
  · exact ((volume.measurePreserving_sub_left (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h
  · exact ((measurePreserving_sub_right volume (sidePath v .left 0)).measure_preimage hS.nullMeasurableSet).trans h

/-- The entries which are lost. -/
def BadEntry (T : TreeSpace Ω) (s : Side) (k : ℕ) : Set (Past Ω) :=
  ({x | (height (T.path (x.1 0)) s (x.2.2 [] (k + 1)), T.path (x.1 0)) ∈ Lost s} ∪ {x | height (T.path (x.1 0)) s (x.2.2 [] (k + 1)) = 0}) ∩ {x | volume {h : ℝ | (h, T.path (x.1 0)) ∈ Lost s} = 0}

theorem measurableSet_badEntry (hT : IsDiskTree T) (s : Side) (k : ℕ) : MeasurableSet (BadEntry T s k) := by
  have hv : Measurable fun x : Past Ω => T.path (x.1 0) := hT.2.2.1.comp ((measurable_pi_apply 0).comp measurable_fst)
  have hm : Measurable fun x : Past Ω => x.2.2 [] (k + 1) := measurable_mark _ _
  have hl : Measurable fun x : Past Ω => sidePath (T.path (x.1 0)) .left 0 := (P142.measurable_side .left 0).comp hv
  have hh : Measurable fun x : Past Ω => height (T.path (x.1 0)) s (x.2.2 [] (k + 1)) := by
    cases s
    · exact hl.sub hm
    · exact hm.sub hl
  exact (((hh.prodMk hv) (measurableSet_lost s)).union (hh (measurableSet_singleton 0))).inter
    (((measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (measurableSet_lost s)).comp hv) (measurableSet_singleton 0))

theorem swallowed_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ j, j ≠ firstIndex (startRim Φ.start) (fun k => Φ.marks z [] (k + 1)) →
    ∀ s, height (Φ.path z []) s (Φ.marks z [] (j + 1)) ≠ 0 ∧ (0 < height (Φ.path z []) s (Φ.marks z [] (j + 1)) →
      height (Φ.path z []) s (Φ.marks z [] (j + 1)) < sidePath (Φ.path z []) s 0 →
      Swallow (Φ.path z []) s (height (Φ.path z []) s (Φ.marks z [] (j + 1)))) := by
  have hT := h.1
  have := hT.1
  have := P488.split_prob hT
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hac : ∀ j < 1, Φ.law.map (fun z => Φ.node z (([0] : List ℕ).take j)) ≪ T.law := fun j _ => node_law h _
  have h3 : ∀ᵐ z ∂Φ.law, ∀ q : (List Line × ℕ) × Bool, (∀ j < 1, ¬ Reads [0] (ofList q.1.1) j ([], q.1.2 + 1)) →
      Follows Φ [0] ω0 (ofList q.1.1) 1 z → past Φ [0] ω0 1 z ∉ BadEntry T (if q.2 then .left else .right) q.1.2 := by
    rw [ae_all_iff]; intro q
    by_cases hr : ∀ j < 1, ¬ Reads [0] (ofList q.1.1) j ([], q.1.2 + 1)
    · filter_upwards [unread_null h [0] ω0 (ofList q.1.1) 1 le_rfl hac hr _
        (measurableSet_badEntry hT (if q.2 then .left else .right) q.1.2) fun V y m => by
          by_cases h0 : volume {h : ℝ | (h, T.path (V 0)) ∈ Lost (if q.2 then .left else .right)} = 0
          · refine le_antisymm ((measure_mono fun t ht => ?_).trans (height_null (S := {h : ℝ | (h, T.path (V 0)) ∈
              Lost (if q.2 then .left else .right)} ∪ {0}) ((measurable_prodMk_right
              (measurableSet_lost (if q.2 then .left else .right))).union (measurableSet_singleton 0))
              (measure_union_null h0 Real.volume_singleton) (T.path (V 0)) (if q.2 then .left else .right)).le) bot_le
            have ht1 := ht.1
            change (height (T.path (V 0)) (if q.2 then .left else .right) (put m ([], q.1.2 + 1) t [] (q.1.2 + 1)), T.path (V 0)) ∈ Lost (if q.2 then .left else .right) ∨
              height (T.path (V 0)) (if q.2 then .left else .right) (put m ([], q.1.2 + 1) t [] (q.1.2 + 1)) = 0 at ht1
            rw [put_same m ([], q.1.2 + 1) t] at ht1
            exact ht1
          · have : {t | (V, y, put m ([], q.1.2 + 1) t) ∈ BadEntry T (if q.2 then .left else .right) q.1.2} = ∅ :=
              eq_empty_of_forall_notMem fun t ht => h0 ht.2
            rw [this, measure_empty]] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  have h4 : ∀ᵐ z ∂Φ.law, ∀ s, volume {h : ℝ | (h, Φ.path z []) ∈ Lost s} = 0 := by
    have h5 : ∀ᵐ v ∂uniformSplitLaw 1, ∀ s, volume {h : ℝ | (h, v) ∈ Lost s} = 0 := by
      filter_upwards [lost_null .left, lost_null .right] with v h1 h2 s
      cases s
      · exact h1
      · exact h2
    rw [← (P488.path_law hT).map_eq] at h5
    exact ae_of_ae_map (h.2.2.2.2.1 []).aemeasurable ((node_law h []).ae_le (ae_of_ae_map hT.2.2.1.aemeasurable h5))
  filter_upwards [h3, h4, ray_ae h [0] 1 hac] with z h5 h9 ⟨h6, h7, h8⟩ k hk s
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ [0] z) 1
  have hb : (Φ.rim z []).birth = [] := (start_std Φ.start).1
  have h10 := h5 ((l, k), decide (s = .left)) (fun j hj hr => ?_) (fun j hj => ?_)
  · have e : (if (((l, k), decide (s = .left)) : (List Line × ℕ) × Bool).2 then Side.left else .right) = s := by cases s <;> rfl
    rw [e] at h10
    refine ⟨fun h0 => h10 ⟨.inr h0, h9 s⟩, fun hs0 hs1 => ?_⟩
    by_contra hns
    exact h10 ⟨.inl ⟨hs0, hs1, hns⟩, h9 s⟩
  · obtain rfl : j = 0 := by omega
    rcases hr with hr | ⟨-, hr⟩
    · rw [hl 0 (by omega)] at hr
      have e2 := congrArg Prod.snd hr
      change k + 1 = firstIndex (startRim Φ.start) (fun k => Φ.marks z (startRim Φ.start).birth (k + 1)) + 1 at e2
      rw [(start_std Φ.start).1] at e2
      exact hk (Nat.succ_injective e2)
    · exact absurd (congrArg Prod.snd hr) (by simp)
  · rw [script_ask h.2.2.1 (d := 1) (by simp) h6 h7 h8 ω0 hj.le hj.le]
    exact (askOf_script T [0] j (fun i hi => hl i (by omega)) _).symm

end CriticalFK.P1230
