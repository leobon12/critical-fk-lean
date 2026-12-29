import CriticalFK.P1590Late
import CriticalFK.P1590Path
import CriticalFK.P1193Plan

/-! **P1590: `P1193.Gap3` (`P1193.RootLimit`)**: words, sizes and modes at the first step of an inherited entry converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1590
open I01 P564 P1193 S07 S48 S08 P660 P908 P1230
open P1727 (Nice Coupled rank_exists)

variable {N : ℕ → ℕ} {M : ℕ → EntryMode} {m : EntryMode} {e : EntryExtra} {x : ℕ → ℝ} {u : ℝ} {q : ℕ → Word} {v : CornerPath}

/-- **Modes of the disk of a jump.** -/
theorem Sample.modes (h : Sample N M m e x u q v) {st : ℕ → ℕ → ℕ} (hN : P1230.Near N q v st) {i : ℕ} {t : ℝ≥0} {a : F14.Side}
    (hj : jumpEnumeration v i = some (t, continuumSide a)) :
    Tendsto (fun n => childMode (N n) (M n) (q n) (st i n)) atTop
      (𝓝 (modeAt x e.1 e.2.1 e.2.2 u v (t, continuumSide a) (sideJump v (continuumSide a) t)).1) ∧
    Tendsto (fun n => entryExtra (childMode (N n) (M n) (q n) (st i n))) atTop
      (𝓝 (modeAt x e.1 e.2.1 e.2.2 u v (t, continuumSide a) (sideJump v (continuumSide a) t)).2) := by
  have hR := h.ends.regular
  have hJ : IsJump v (t, continuumSide a) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  have hL := h.labels
  simp only [childMode_eq]
  rcases hJ.2.2.lt_or_gt with hneg | hpos
  · dsimp only at hneg
    have hsides : ∀ s, Tendsto (fun n => ((q n).1.get s : ℝ) / N n) atTop (𝓝 (sidePath v (continuumSide s) 0)) := fun s => by
      simp only [(h.coupled.1 _).1]
      cases s
      · change Tendsto _ _ (𝓝 (sidePath v .left 0)); rw [h.ends.start.1]; exact h.left
      · change Tendsto _ _ (𝓝 (sidePath v .right 0)); rw [h.ends.start.2]; exact h.right
    have hu1 : 0 < u ∧ u < 1 := ⟨hL.low.trans_lt h.aim.1, h.aim.2.trans_le hL.high⟩
    obtain ⟨j, c, K, hB⟩ := hN.bridge (w := fun _ => none) (s := none) ⟨fun _ _ => rfl, fun p hp => by cases hp⟩ le_rfl hsides
      (by rw [h.ends.start.1]; exact hu1) (by rw [h.ends.start.1, h.ends.start.2]; ring) (P183.sidePath_nonneg hR) hj hneg
    have hF := h.fit hB hJ hneg
    obtain ⟨g1, g2, -⟩ := window_ok (u := u) hR hJ
    have hw : window u v (t, continuumSide a) (sideJump v (continuumSide a) t) =
        cut u (continuumSide a) (sidePath v (continuumSide a) t) (lowest v (continuumSide a) t) |sideJump v (continuumSide a) t| := by
      unfold window; rw [ite_eq_right (not_lt.2 hneg.le), lowest_eq (P183.sidePath_nonneg hR) _ hJ.1]
    have hs : signAt (continuumSide a) (sideJump v (continuumSide a) t) = (false, false) := ite_eq_right (not_lt.2 hneg.le)
    rw [hw] at g1 g2
    unfold modeAt
    dsimp only
    rw [hw, hs]
    have hsg : ∀ᶠ n in atTop, signOf (q n) (st i n) = (false, false) := hB.step.mono fun n hn => by unfold signOf; rw [hn]
    obtain ⟨g3, g4⟩ := hF.limit hL g2 g1 hsg
    refine ⟨g3.congr' (hB.size.mono fun n hn => ?_), g4.congr' (hB.size.mono fun n hn => ?_)⟩ <;> dsimp only <;> rw [hn]
  · dsimp only at hpos
    have hw : window u v (t, continuumSide a) (sideJump v (continuumSide a) t) = (0, 0, 0, 1) := ite_eq_left hpos
    unfold modeAt
    dsimp only
    rw [hw]
    refine fresh_lim (p := fun n l => childSpot (q n) (st i n) (slotOf (N n) ((M n).2.2.1 l))) (j := fun n => P909.sizeAt (q n) (st i n)) ?_ ?_
    · filter_upwards [hN.jump _ t _ hj 1 one_pos] with n ⟨s', c, g1, g2, g3, g4, _⟩
      cases s' with
      | face s runs =>
        refine ⟨fun l => P1727.childSpot_face g1 _, ?_⟩
        unfold signOf signAt
        rw [g1, ite_eq_left hpos]
        dsimp only
        have g3 : continuumSide s = continuumSide a := g3
        rw [← g3]; cases s <;> simp [continuumSide]
      | bridge s j =>
        exfalso
        rw [sign_pos hpos] at g4
        have h1 : ((F14.Step.bridge s j).increment : ℝ) < 0 := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          simp only [F14.Step.increment]; push_cast; linarith
        rw [sign_neg h1] at g4
        exact absurd g4 (by decide)
    · exact not_lt.2 ((min_le_right _ _).trans (le_max_right _ _))

/-- **One rank at one sample.** -/
theorem Sample.rank (h : Sample N M m e x u q v) (i : ℕ) :
    (∀ᶠ n in atTop, i < (q n).2.length ∧ survivor (q n) < P909.sizeAt (q n) (P909.pick (q n) i)) ∧
    Tendsto (fun n => (P909.sizeAt (q n) (P909.pick (q n) i) : ℝ) / N n) atTop (𝓝 (jumpSize v (bySize v i))) ∧
    Tendsto (fun n => childMode (N n) (M n) (q n) (P909.pick (q n) i)) atTop (𝓝 (kidMode x e.1 e.2.1 e.2.2 u i v).1) ∧
    Tendsto (fun n => entryExtra (childMode (N n) (M n) (q n) (P909.pick (q n) i))) atTop (𝓝 (kidMode x e.1 e.2.1 e.2.2 u i v).2) := by
  obtain ⟨hv1, ⟨st, hN⟩, hS⟩ := h.coupled
  have hr := h.ends.rank
  have ht := h.ends.regular.2.1
  have hpick := hN.pick_eq ht hr i
  have hsome := (P910.bySize_rank ht hr i).1
  obtain ⟨⟨t, a'⟩, hj⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨a, rfl⟩ := side_of a'
  have hy := P660.jump_pos hsome
  have hsz : Tendsto (fun n => (P909.sizeAt (q n) (P909.pick (q n) i) : ℝ) / N n) atTop (𝓝 (jumpSize v (bySize v i))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hN.sizes hsome hε, hpick] with n g1 g2
    rw [Real.dist_eq, g2]; exact g1.2
  obtain ⟨g1, g2⟩ := h.modes hN hj
  rw [kidMode_eq hr hj]
  refine ⟨?_, hsz, g1.congr' (hpick.mono fun n hn => by dsimp only; rw [hn]), g2.congr' (hpick.mono fun n hn => by dsimp only; rw [hn])⟩
  filter_upwards [rank_exists hN ht hr i, hS _ (half_pos hy), hsz.eventually (lt_mem_nhds (half_lt_self hy)), h.size.eventually_gt_atTop 0]
    with n b1 b2 b3 b4
  refine ⟨b1, ?_⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hv1 n).2
  have e1 : survivor (q n) = d.perimeter := by unfold survivor; rw [hd]; rfl
  rw [e1]
  rw [lt_div_iff₀ (by exact_mod_cast b4)] at b3
  exact_mod_cast (b2 d hd).trans b3

/-- **The task.** -/
theorem Gap3_of : CriticalFK.P1193.Gap3 := by
  have := P163.countable_step
  have := P163.countable_lengths
  intro m e hreg hm
  obtain ⟨x, hL, hx⟩ := labels_of hreg hm
  set u := x (firstIn e.1) with hu_def
  have hue : u ∈ Ioo e.2.1 e.2.2 := hL.mem _ (firstIn_spec hL).1
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hL.low.trans_lt hue.1, hue.2.trans_le hL.high⟩
  have hnice : ∀ᵐ v ∂cornerLaw (u, 1 - u), (∀ l, Nice v u (fun _ => x l) (fun _ => x l)) ∧ Nice v u (fun _ => e.2.1) (fun _ => e.2.2) :=
    (ae_all_iff.2 fun l => P1727.nice_ae hu _ _).and (P1727.nice_ae hu _ _)
  refine ⟨u, hu, kidMode x e.1 e.2.1 e.2.2 u, fun i => (measurable_kidMode _ _ _ _ _ i).aemeasurable, ?_, fun n m' hn hm' he => ?_⟩
  · filter_upwards [hnice] with v hv i using kidMode_reg hL hv.2.regular hv.2.rank i
  have haim := aim_eq hL hx hn hm' he
  refine ⟨haim.mono fun j hj => hj.1, ?_⟩
  -- from `j₀` on the first target exists
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 haim
  have hsh : Tendsto (fun j => j₀ + j) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_left j j₀) tendsto_id
  have hp : ∀ j, 0 < aim (n (j₀ + j)) (m' (j₀ + j)) ∧ aim (n (j₀ + j)) (m' (j₀ + j)) < n (j₀ + j) ∧
      aim (n (j₀ + j)) (m' (j₀ + j)) = slotOf (n (j₀ + j)) ((m' (j₀ + j)).2.2.1 (firstIn e.1)) := fun j => hj₀ _ (Nat.le_add_right _ _)
  have hper : ∀ j, (splitAt (n (j₀ + j)) (m' (j₀ + j))).perimeter = n (j₀ + j) := fun j => (split_perimeter (hp j).1 (hp j).2.1).1
  have hn' : Tendsto (fun j => n (j₀ + j)) atTop atTop := hn.comp hsh
  have hm'' : Tendsto (fun j => m' (j₀ + j)) atTop (𝓝 m) := hm'.comp hsh
  have he' : Tendsto (fun j => entryExtra (m' (j₀ + j))) atTop (𝓝 e) := he.comp hsh
  obtain ⟨hl, hr⟩ := split_lim hL hx hn' hm'' hp
  obtain ⟨ι, hι, μ, q, hμ, hqm, hQ, hv, hc⟩ := coupled_late (b := fun j => splitAt (n (j₀ + j)) (m' (j₀ + j))) (z := (u, 1 - u))
    (by simp only [hper]; exact hn') hu.1 (by change 0 < 1 - u; linarith [hu.2]) (by simp only [hper]; exact hl) (by simp only [hper]; exact hr)
  simp only [hper] at hc
  have hιt := hι.tendsto_atTop
  have hF : Measurable fun y => ((fun j => q j y), y.2) := (measurable_pi_iff.2 hqm).prodMk measurable_snd
  refine ⟨fun j => j₀ + ι j, fun a b hab => Nat.add_lt_add_left (hι hab) _, μ.map fun y => ((fun j => q j y), y.2),
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, fun j => ?_, ?_, P192.ae_map_push hF ?_⟩
  · rw [Measure.map_map (by fun_prop) hF]
    ext S hS
    rw [Measure.map_apply (by exact hqm j) hS]
    exact hQ j S
  · rw [Measure.map_map measurable_snd hF]; exact hv
  have hnice' := hnice
  rw [← hv] at hnice'
  filter_upwards [hc, ae_of_ae_map measurable_snd.aemeasurable hnice'] with y hy hny
  refine ⟨hy.2, fun i => ?_⟩
  exact Sample.rank (N := fun j => n (j₀ + ι j)) (M := fun j => m' (j₀ + ι j)) (q := fun j => q j y)
    ⟨hn'.comp hιt, hm''.comp hιt, he'.comp hιt, hL, hx, hue, fun j => hper _, hl.comp hιt, hr.comp hιt, hy.1, hny.1, hny.2⟩ i

end CriticalFK.P1590
#print axioms CriticalFK.P1590.Gap3_of
