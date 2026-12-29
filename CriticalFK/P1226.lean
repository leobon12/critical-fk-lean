import CriticalFK.P652
import CriticalFK.P908Good
import CriticalFK.P909Plan

/-! P1226: `P909.Gap1`, fans for all start windows on one noise space. The world of `P652Build` (root disk, all numbers, one uniform for each
address) does not depend on the start window, so the fans of `P652` for all windows live on it together. By `P908.stable_index` the questions
at an address are finally EQUAL when the windows converge, and equal questions with the same uniform have the same answer. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1226
open S48 P658 P908 P909

/-! Measurability in window and noise together. -/

def coordOf (s : P909.Start) : Coord := toCoord (startRim (toStart s))

theorem measurable_coordOf : Measurable coordOf := by
  have e : coordOf = fun s : P909.Start => if s.1 = true then (([], s.2.1, s.2.2, 0, 1) : Coord) else ([], 0, 1, 0, 1) := by
    funext ⟨b, p⟩
    cases b <;> rfl
  rw [e]
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_const.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))) measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {f : (LoopDisk × ℝ) → unitInterval → Ω}

theorem measurable_quest (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) :
    ∀ r, Measurable fun p : P909.Start × P652.World => P652.quest T f (toStart p.1) r p.2
  | [] => by
    have hc : Measurable fun p : P909.Start × P652.World => coordOf p.1 := measurable_coordOf.comp measurable_fst
    exact hc.prodMk (measurable_snd.fst.fst.prodMk
      (P652.measurable_own.comp (hc.prodMk (P652.measurable_aim.comp (hc.prodMk measurable_snd.fst.snd)))))
  | i :: r => by
    have ih := measurable_quest hT hf r
    have hn : Measurable fun p : P909.Start × P652.World => f (P652.quest T f (toStart p.1) r p.2).2 (p.2.2 r.reverse) :=
      hf.comp (ih.snd.prodMk ((measurable_pi_apply r.reverse).comp measurable_snd.snd))
    exact (P652.measurable_ahead hT (r.reverse ++ [i]) i).comp (measurable_snd.fst.snd.prodMk (ih.fst.prodMk hn))

theorem measurable_node (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) (a : List ℕ) :
    Measurable fun p : P909.Start × P652.World => (P652.fan T f (toStart p.1)).node p.2 a :=
  hf.comp ((measurable_quest hT hf a.reverse).snd.prodMk ((measurable_pi_apply a).comp measurable_snd.snd))

/-! Converging windows. -/

theorem near_start {s : P909.Start} {t : ℕ → P909.Start} (h : ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart s) (toStart (t n))) :
    Near (startRim (toStart s)) fun n => startRim (toStart (t n)) := by
  cases hs : toStart s with
  | none =>
    refine (near_const _).congr ?_
    filter_upwards [h 1 one_pos] with n hn
    cases ht : toStart (t n) with
    | none => rfl
    | some q => rw [hs, ht] at hn; exact hn.elim
  | some p =>
    have e : ∀ δ > 0, ∀ᶠ n in atTop, (startRim (toStart (t n))).birth = [] ∧ (startRim (toStart (t n))).origin = 0 ∧
        (startRim (toStart (t n))).rate = 1 ∧ |p.1 - (startRim (toStart (t n))).lo| < δ ∧ |p.2 - (startRim (toStart (t n))).hi| < δ := by
      intro δ hδ
      filter_upwards [h δ hδ] with n hn
      cases ht : toStart (t n) with
      | none => rw [hs, ht] at hn; exact hn.elim
      | some q => rw [hs, ht] at hn; exact ⟨rfl, rfl, rfl, hn.1, hn.2⟩
    refine ⟨(e 1 one_pos).mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩, ?_, ?_⟩
    · refine Metric.tendsto_nhds.2 fun δ hδ => (e δ hδ).mono fun n hn => ?_
      rw [dist_comm, Real.dist_eq]; exact hn.2.2.2.1
    · refine Metric.tendsto_nhds.2 fun δ hδ => (e δ hδ).mono fun n hn => ?_
      rw [dist_comm, Real.dist_eq]; exact hn.2.2.2.2

/-! What a question reads. -/

theorem rimFrom_congr {p p' : List ℕ → S07.CornerPath} : ∀ (a b : List ℕ) (R : Rim),
    (∀ c, c <+: a → c ≠ a → p (b ++ c) = p' (b ++ c)) → rimFrom p b R a = rimFrom p' b R a
  | [], _, _, _ => rfl
  | i :: a, b, R, h => by
    have h0 : p b = p' b := by simpa using h [] (List.nil_prefix) (by simp)
    unfold rimFrom
    rw [h0]
    refine rimFrom_congr a _ _ fun c hc hc' => ?_
    have := h (i :: c) (by simpa using hc) (by simpa using hc')
    simpa using this

theorem aim_eq (R : Rim) (m : P660.Marks) :
    P652.aim (toCoord R) m = m R.birth (P660.firstIndex R (P908.list m R) + 1) := by
  have h := idxM_eq R m
  change m R.birth (idxM (toCoord R) m + 1) = _
  rw [h]; rfl

/-- Two rims with the same address, position and first entry aim at the same place. -/
theorem own_aim {R R' : Rim} {m : P660.Marks} (h : R'.birth = R.birth ∧ R'.origin = R.origin ∧ R'.rate = R.rate)
    (hi : P660.firstIndex R' (P908.list m R') = P660.firstIndex R (P908.list m R)) :
    P652.ownC (toCoord R') (P652.aim (toCoord R') m) = P652.ownC (toCoord R) (P652.aim (toCoord R) m) := by
  rw [aim_eq, aim_eq, hi, h.1]
  change (_ - R'.origin) * R'.rate = (_ - R.origin) * R.rate
  rw [h.2.1, h.2.2]

/-- Disk and target of the child `b`, from the sample of the parent and the coordinates of the rim. -/
def look (T : TreeSpace Ω) (b : List ℕ) (i : ℕ) (m : P660.Marks) (ω : Ω) (c : Coord) : LoopDisk × ℝ :=
  let y := T.disk (T.shift (rankM (T.path ω) i) ω)
  (if c.1 = b then turn (m b 0) y else y, P652.ownC c (P652.aim c m))

theorem quest_snoc (hu : ∀ q s, P652.Usable (T.path (f q s))) (w : Option (ℝ × ℝ)) (z : P652.World) (a : List ℕ) (i : ℕ) :
    (P652.quest T f w (a ++ [i]).reverse z).2 =
      look T (a ++ [i]) i z.1.2 ((P652.fan T f w).node z a) (toCoord ((P652.fan T f w).rim z (a ++ [i]))) := by
  rw [P652.fan_rim w hu z (a ++ [i])]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, P652.quest, P652.ahead,
    List.reverse_reverse]
  rfl

/-- **Stability.** On a typical sample the questions at each address are finally the same. -/
theorem quest_stable (hu : ∀ q s, P652.Usable (T.path (f q s))) {w : Option (ℝ × ℝ)} {ws : ℕ → Option (ℝ × ℝ)} {z : P652.World}
    (hz : Typical ((P652.fan T f w).path z) z.1.2 (startRim w)) (hw : Near (startRim w) fun n => startRim (ws n)) (a : List ℕ) :
    ∀ c, c <+: a → ∀ᶠ n in atTop, (P652.quest T f (ws n) c.reverse z).2 = (P652.quest T f w c.reverse z).2 := by
  have h0 : (startRim w).birth = [] ∧ 0 < (startRim w).rate := by cases w <;> simp [startRim, Rim.whole]
  induction a using List.reverseRecOn with
  | nil =>
    intro c hc
    rw [List.prefix_nil.1 hc]
    filter_upwards [stable_index hz h0.1 h0.2 hw []] with n hn
    exact Prod.ext rfl (own_aim hn.1 hn.2)
  | append_singleton a i ih =>
    intro c hc
    rcases List.prefix_concat_iff.1 hc with rfl | hc
    · have h1 : ∀ᶠ n in atTop, ∀ c ∈ a.inits.toFinset, (P652.quest T f (ws n) c.reverse z).2 = (P652.quest T f w c.reverse z).2 :=
        (Filter.eventually_all_finset _).2 fun c hc => ih c (by simpa [List.mem_inits] using hc)
      filter_upwards [stable_index hz h0.1 h0.2 hw (a ++ [i]), h1] with n hn h2
      have h3 : ∀ c, c <+: a → (P652.fan T f (ws n)).node z c = (P652.fan T f w).node z c := fun c hc =>
        congrArg (fun q => f q (z.2 c)) (h2 c (by simpa [List.mem_inits] using hc))
      have h4 : (P652.fan T f (ws n)).rim z (a ++ [i]) = rimFrom ((P652.fan T f w).path z) [] (startRim (ws n)) (a ++ [i]) := by
        refine rimFrom_congr (a ++ [i]) [] _ fun c hc hc' => ?_
        rcases List.prefix_concat_iff.1 hc with h | h
        · exact absurd h hc'
        · exact congrArg T.path (h3 c h)
      rw [quest_snoc hu, quest_snoc hu, h3 a List.prefix_rfl, h4]
      refine Prod.ext ?_ (own_aim hn.1 hn.2)
      change (if (rimFrom _ [] (startRim (ws n)) (a ++ [i])).birth = a ++ [i] then _ else _) = _
      rw [hn.1.1]
      rfl
    · exact ih c hc

/-- **`P909.Gap1`.** The two named inputs are not needed: they are proved (P651, P662) and enter through `P660.node_law`. -/
theorem Gap1_of : CriticalFK.P909.Gap1 := by
  intro _ _ Ω _ _ T hT hF
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  obtain ⟨f, hf, ha, hu, κ, hR, hκ⟩ := P652.exists_draw hT
  have sL := P652.standard_loopDisk
  have sM : StandardBorelSpace P660.Marks := inferInstanceAs (StandardBorelSpace (List ℕ → ℕ → ℝ))
  have pu : IsProbabilityMeasure unitLaw := P660.unit_prob hT
  have hvalid : ∀ s : P909.Start, Valid s → ∀ p, toStart s = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    rintro ⟨b, q⟩ h p hp
    cases b
    · exact absurd hp (by simp [toStart])
    · have : q = p := by simpa [toStart] using hp
      exact this ▸ h rfl
  have hfan : ∀ s : P909.Start, Valid s → IsFan (P652.fan (P652.more T) f (toStart s)) := fun s h =>
    P652.fan_isFan (toStart s) (P652.more_tree hT) (P652.more_free hT hF) (hvalid s h) hf ha hu hR hκ
  let M : Master T :=
    { N := P652.World
      space := inferInstance
      standard := inferInstance
      law := P652.worldLaw
      node := fun s z a => P652.back ω0 ((P652.fan (P652.more T) f (toStart s)).node z a)
      marks := fun z => z.1.2 }
  refine ⟨M, P652.world_prob, fun a => (P652.measurable_back ω0).comp (measurable_node (P652.more_tree hT) hf a), measurable_fst.snd,
    fun s h => P652.restrict_isFan (hfan s h) hT hF ω0, fun s t hs _ hc => ?_⟩
  change ∀ᵐ z ∂P652.worldLaw, _
  filter_upwards [typical_ae (hfan s hs)] with z hz a
  filter_upwards [quest_stable hu hz.1 (near_start hc) a a List.prefix_rfl] with n hn
  exact congrArg (fun q => P652.back ω0 (f q (z.2 a))) hn

end CriticalFK.P1226
#print axioms CriticalFK.P1226.Gap1_of
