import CriticalFK.P462Closed
import CriticalFK.P462Capacity

/-! P462, 5: the specification determines the exploration (`TourUnique`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {h : HField} {g : S05.Geometry}

/-- The run of a loop is continuous. -/
theorem Ok.run_cont (H : Ok h) {n : ℕ} (hn : Met h n) : ContinuousOn (fun q : ℝ≥0 => loopRun h n q) (Icc 0 1) := by
  have hp := pauseLen_pos n
  have hc : Continuous fun q : ℝ≥0 => slow h (slowBefore h (contact h n) + pauseLen n * q).toNNReal :=
    H.sc.comp (by fun_prop)
  refine hc.continuousOn.congr fun q hq => ?_
  have h1 : (0 : ℝ) ≤ q := q.2
  have h2 : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  have h0 : 0 ≤ slowBefore h (contact h n) + pauseLen n * q := add_nonneg (before_nn _ _) (by positivity)
  have e : ((slowBefore h (contact h n) + pauseLen n * q).toNNReal : ℝ) = _ := Real.coe_toNNReal _ h0
  have ht : slowTrunk h (slowBefore h (contact h n) + pauseLen n * q).toNNReal = contact h n := by
    refine st_eq ?_ ?_
    · rw [e]; nlinarith
    · rw [e, H.after_eq hn]; nlinarith
  show _ = slow h _
  rw [H.slow_loop hn ht, e, add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']

theorem run_image (n : ℕ) : (fun q : ℝ≥0 => loopRun h n q) '' Icc 0 1 = loopRun h n '' Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, ⟨q.2, by exact_mod_cast hq.2⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq.1⟩, ⟨bot_le, NNReal.coe_le_coe.1 (by exact hq.2)⟩, rfl⟩

/-- The tour of the loop `n` in `g`. -/
def Tr (h : HField) (g : S05.Geometry) (n : ℕ) (a b : ℝ≥0) : Prop := ∃ j, g.excursion j = some (a, b) ∧ Tours h g n a b

theorem tr_exists (G : IsTour h g) {n : ℕ} (hn : Met h n) : ∃ a b, Tr h g n a b := by
  obtain ⟨j, ⟨a, b, h1, h2⟩, -⟩ := G.all n hn
  exact ⟨a, b, j, h1, h2⟩

theorem tr_unique (G : IsTour h g) {n : ℕ} (hn : Met h n) {a b a' b' : ℝ≥0} (h1 : Tr h g n a b) (h2 : Tr h g n a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨i, hi, ti⟩ := h1
  obtain ⟨j, hj, tj⟩ := h2
  have e : i = j := (G.all n hn).unique ⟨a, b, hi, ti⟩ ⟨a', b', hj, tj⟩
  subst e
  rw [hi] at hj
  simpa using hj

/-- The pauses of the clock are the tours. -/
theorem clock_iff (H : Ok h) (G : IsTour h g) {n : ℕ} (hn : Met h n) {a b : ℝ≥0} (ht : Tr h g n a b) {t : ℝ≥0} :
    g.clock t = contact h n ↔ t ∈ Icc a b := by
  have hlt : a < b := ht.choose_spec.2.lt
  have hst : ∀ t ∈ Icc a b, g.clock t = contact h n := ht.choose_spec.2.still
  refine ⟨fun e => ?_, hst t⟩
  have key : ∀ s t, s < t → g.clock s = contact h n → g.clock t = contact h n → a ≤ s ∧ t ≤ b := by
    intro s t hs e1 e2
    obtain ⟨j, a', b', hj, h1, h2⟩ := G.pause s t hs (e1.trans e2.symm)
    obtain ⟨m, hm, tm⟩ := G.tours j a' b' hj
    have : m = n := H.contact_inj hm hn ((tm.still s ⟨h1, hs.le.trans h2⟩).symm.trans e1)
    subst this
    obtain ⟨rfl, rfl⟩ := tr_unique G hn ht ⟨j, hj, tm⟩
    exact ⟨h1, h2⟩
  constructor
  · by_contra hc
    exact absurd (key t a (not_le.1 hc) e (hst a ⟨le_rfl, hlt.le⟩)).1 hc
  · by_contra hc
    exact absurd (key b t (not_le.1 hc) (hst b ⟨hlt.le, le_rfl⟩) e).2 hc

theorem inTour_tr (G : IsTour h g) {t : ℝ≥0} (ht : InTour g t) : ∃ n a b, Met h n ∧ Tr h g n a b ∧ t ∈ Ioo a b := by
  obtain ⟨j, a, b, hj, hI⟩ := ht
  obtain ⟨n, hn, tn⟩ := G.tours j a b hj
  exact ⟨n, a, b, hn, ⟨j, hj, tn⟩, hI⟩

/-- **Each tour is the standard run, up to an increasing change of time.** -/
theorem run_exists (H : Ok h) (G : IsTour h g) {n : ℕ} (hn : Met h n) {a b : ℝ≥0} (ht : Tr h g n a b) :
    ∃ ρ : ℝ≥0 → ℝ≥0, StrictMonoOn ρ (Icc a b) ∧ ρ a = 0 ∧ ρ b = 1 ∧ ρ '' Icc a b = Icc 0 1 ∧
      ∀ t ∈ Icc a b, g.full t = loopRun h n (ρ t) := by
  obtain ⟨j, hj, T⟩ := ht
  have hT : Tr h g n a b := ⟨j, hj, T⟩
  obtain ⟨-, -, h0, h1, h2, h3, h4⟩ := H.loop n hn
  have ha : g.full a = trunkAt h (contact h n) := by
    have hna : ¬ InTour g a := by
      intro k
      obtain ⟨m, a', b', hm, tm, hI⟩ := inTour_tr G k
      have e : m = n := H.contact_inj hm hn (((clock_iff H G hm tm).2 (Ioo_subset_Icc_self hI)).symm.trans
        (T.still a ⟨le_rfl, T.lt.le⟩))
      subst e
      obtain ⟨rfl, rfl⟩ := tr_unique G hn hT tm
      exact lt_irrefl _ hI.1
    rw [(G.off a hna).1, G.trunk, T.still a ⟨le_rfl, T.lt.le⟩]
  obtain ⟨z, hz⟩ := filling_ne hn
  have hk : turn h n ≠ 0 := by rcases turn_eq h n with e | e <;> rw [e] <;> decide
  refine reparam_mono T.lt one_pos G.full.1.continuousOn (H.run_cont hn) T.once ?_ T.closed ?_ ?_ ?_ hk (T.winds z hz) (h4 z hz)
  · intro s hs t ht e
    exact NNReal.coe_injective (h2 ⟨s.2, by exact_mod_cast hs.2⟩ ⟨t.2, by exact_mod_cast ht.2⟩ e)
  · simpa using h1.symm
  · rw [ha]; simpa using h0.symm
  · rw [T.onto, run_image, h3]

theorem geometry_ext {g g' : S05.Geometry} (h1 : g.full = g'.full) (h2 : g.trunk = g'.trunk) (h3 : g.driver = g'.driver)
    (h4 : g.force = g'.force) (h5 : g.clock = g'.clock) (h6 : g.complete = g'.complete)
    (h7 : g.excursion = g'.excursion) : g = g' := by
  cases g; cases g'; simp_all

/-- **The change of time from a tour to the slow time.** -/
theorem exists_time (H : Ok h) (G : IsTour h g) : ∃ θ : ℝ≥0 → ℝ≥0, Tc θ ∧ (∀ t, slowTrunk h (θ t) = g.clock t) ∧
    ∀ t, slow h (θ t) = g.full t := by
  have hex : ∀ n, ∃ (a b : ℝ≥0) (ρ : ℝ≥0 → ℝ≥0), Met h n → Tr h g n a b ∧ StrictMonoOn ρ (Icc a b) ∧ ρ a = 0 ∧ ρ b = 1 ∧
      ρ '' Icc a b = Icc 0 1 ∧ ∀ t ∈ Icc a b, g.full t = loopRun h n (ρ t) := by
    intro n
    by_cases hn : Met h n
    · obtain ⟨a, b, ht⟩ := tr_exists G hn
      obtain ⟨ρ, hρ⟩ := run_exists H G hn ht
      exact ⟨a, b, ρ, fun _ => ⟨ht, hρ⟩⟩
    · exact ⟨0, 0, id, fun k => absurd k hn⟩
  choose A B ρ hρ using hex
  let x : ℝ≥0 → ℝ := fun t => if K : ∃ n, Met h n ∧ contact h n = g.clock t then
    pauseLen (Nat.find K) * ρ (Nat.find K) t else 0
  have x_in : ∀ {n t}, Met h n → contact h n = g.clock t → x t = pauseLen n * ρ n t := by
    intro n t hn e
    have K : ∃ n, Met h n ∧ contact h n = g.clock t := ⟨n, hn, e⟩
    have e' : Nat.find K = n := H.contact_inj (Nat.find_spec K).1 hn ((Nat.find_spec K).2.trans e.symm)
    show dite _ _ _ = _
    rw [dite_eq_left K, e']
  have x_out : ∀ {t}, (¬ ∃ n, Met h n ∧ contact h n = g.clock t) → x t = 0 := fun K => dite_eq_right K
  have mem : ∀ {n t}, Met h n → contact h n = g.clock t → t ∈ Icc (A n) (B n) := fun hn e =>
    (clock_iff H G hn (hρ _ hn).1).1 e.symm
  have x0 : ∀ t, 0 ≤ x t := by
    intro t
    by_cases K : ∃ n, Met h n ∧ contact h n = g.clock t
    · obtain ⟨n, hn, e⟩ := K
      rw [x_in hn e]; exact mul_nonneg (pauseLen_pos n).le (ρ n t).2
    · rw [x_out K]
  have x1 : ∀ t, slowBefore h (g.clock t) + x t ≤ slowAfter h (g.clock t) := by
    intro t
    by_cases K : ∃ n, Met h n ∧ contact h n = g.clock t
    · obtain ⟨n, hn, e⟩ := K
      have h1 : ρ n t ∈ Icc (0 : ℝ≥0) 1 := (hρ n hn).2.2.2.2.1 ▸ mem_image_of_mem _ (mem hn e)
      have h2 : (ρ n t : ℝ) ≤ 1 := by exact_mod_cast h1.2
      rw [x_in hn e, ← e, H.after_eq hn]
      have := mul_le_mul_of_nonneg_left h2 (pauseLen_pos n).le
      linarith
    · rw [x_out K, add_zero]; exact before_le _ _
  have h0 : ∀ t, 0 ≤ slowBefore h (g.clock t) + x t := fun t => add_nonneg (before_nn _ _) (x0 t)
  let θ : ℝ≥0 → ℝ≥0 := fun t => ⟨slowBefore h (g.clock t) + x t, h0 t⟩
  have hθ : ∀ t, (θ t : ℝ) = slowBefore h (g.clock t) + x t := fun _ => rfl
  have hclock : ∀ t, slowTrunk h (θ t) = g.clock t := fun t =>
    st_eq (by rw [hθ]; linarith [x0 t]) (by rw [hθ]; exact x1 t)
  have hmono : StrictMono θ := by
    intro s t hst
    rw [← NNReal.coe_lt_coe, hθ, hθ]
    rcases eq_or_lt_of_le (G.clock.2.1 hst.le) with e | e
    · obtain ⟨j, a, b, hj, h1, h2⟩ := G.pause s t hst e
      obtain ⟨n, hn, tn⟩ := G.tours j a b hj
      have e1 : contact h n = g.clock s := (tn.still s ⟨h1, hst.le.trans h2⟩).symm
      rw [x_in hn e1, x_in hn (e1.trans e), ← e]
      have h3 : (ρ n s : ℝ) < ρ n t := (hρ n hn).2.1 (mem hn e1) (mem hn (e1.trans e)) hst
      have := mul_lt_mul_of_pos_left h3 (pauseLen_pos n)
      linarith
    · have := (x1 s).trans_lt (after_lt_before (h := h) e)
      linarith [x0 t]
  have hsurj : Function.Surjective θ := by
    intro r
    obtain ⟨M, hM⟩ := (G.clock.2.2.2.eventually_ge_atTop (slowTrunk h r)).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (bot_le : 0 ≤ M) G.clock.1.continuousOn
      (show slowTrunk h r ∈ Icc (g.clock 0) (g.clock M) from ⟨by rw [G.clock.2.2.1]; exact bot_le, hM⟩)
    by_cases K : ∃ n, Met h n ∧ contact h n = slowTrunk h r
    · obtain ⟨n, hn, e⟩ := K
      have hp := pauseLen_pos n
      have h1 := before_st_le h r
      have h2 := le_after_st h r
      rw [← e] at h1 h2
      rw [H.after_eq hn] at h2
      have hq0 : 0 ≤ ((r : ℝ) - slowBefore h (contact h n)) / pauseLen n := div_nonneg (by linarith) hp.le
      have hq1 : ((r : ℝ) - slowBefore h (contact h n)) / pauseLen n ≤ 1 := (div_le_one hp).2 (by linarith)
      have hq : (⟨_, hq0⟩ : ℝ≥0) ∈ ρ n '' Icc (A n) (B n) := by
        rw [(hρ n hn).2.2.2.2.1]; exact ⟨bot_le, NNReal.coe_le_coe.1 (by exact hq1)⟩
      obtain ⟨s, hs, es⟩ := hq
      have hcs := (clock_iff H G hn (hρ n hn).1).2 hs
      refine ⟨s, NNReal.coe_injective ?_⟩
      rw [hθ, hcs, x_in hn hcs.symm, es]
      show _ + _ * (_ / _) = _
      field_simp
      ring
    · refine ⟨t, NNReal.coe_injective ?_⟩
      have h1 := before_st_le h r
      have h2 := le_after_st h r
      rw [after_eq_of_not K] at h2
      rw [hθ, x_out (by rwa [ht]), ht, add_zero]
      exact le_antisymm h1 h2
  let e := hmono.orderIsoOfSurjective θ hsurj
  refine ⟨θ, ⟨e.continuous, hmono, ?_, e.tendsto_atTop⟩, hclock, fun t => ?_⟩
  · refine NNReal.coe_injective ?_
    have K : ¬ ∃ n, Met h n ∧ contact h n = g.clock 0 := by
      rintro ⟨n, hn, k⟩
      rw [G.clock.2.2.1] at k
      exact (H.loop n hn).1.ne' k
    rw [hθ, x_out K, G.clock.2.2.1, before_zero, add_zero]; rfl
  · by_cases K : ∃ n, Met h n ∧ contact h n = g.clock t
    · obtain ⟨n, hn, k⟩ := K
      rw [H.slow_loop hn ((hclock t).trans k.symm), hθ, x_in hn k, k, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (pauseLen_pos n).ne', ← (hρ n hn).2.2.2.2.2 t (mem hn k)]
    · have hn : ¬ InTour g t := by
        intro k
        obtain ⟨n, a, b, hn, tn, hI⟩ := inTour_tr G k
        exact K ⟨n, hn, ((clock_iff H G hn tn).2 (Ioo_subset_Icc_self hI)).symm⟩
      rw [slow_trunk (by rwa [hclock t]), hclock t, (G.off t hn).1, G.trunk]

/-- **Every solution of the specification is given by the formula.** -/
theorem eq_tourOf (H : Ok h) (G : IsTour h g) : ∃ θ, IsCapacity h θ g.driver ∧ g = tourOf h θ g.driver := by
  obtain ⟨θ, T, hcl, hfu⟩ := exists_time H G
  have hfu' : slow h ∘ θ = g.full := funext hfu
  refine ⟨θ, cap_iff.2 ⟨T, G.driver.1, G.driver.2, hfu' ▸ G.trace⟩, ?_⟩
  have hse : ∀ {n a b}, Met h n → Tr h g n a b → a = tourStart h θ n ∧ b = tourEnd h θ n := by
    intro n a b hn ht
    have e : Icc a b = Icc (tourStart h θ n) (tourEnd h θ n) := by
      ext t
      rw [← clock_iff H G hn ht, ← hcl]
      exact ⟨T.of_clock, T.clock⟩
    have hlt : a < b := ht.choose_spec.2.lt
    have h1 := T.lt H hn
    have i1 := (Icc_subset_Icc_iff hlt.le).1 e.le
    have i2 := (Icc_subset_Icc_iff h1.le).1 e.ge
    exact ⟨le_antisymm i2.1 i1.1, le_antisymm i1.2 i2.2⟩
  refine geometry_ext hfu'.symm (funext G.trunk) rfl ?_ (funext fun t => (hcl t).symm) ?_ ?_
  · funext t
    by_cases K : ∃ n, Met h n ∧ t ∈ Ioo (tourStart h θ n) (tourEnd h θ n)
    · obtain ⟨n, hn, hI⟩ := K
      obtain ⟨a, b, ht⟩ := tr_exists G hn
      obtain ⟨rfl, rfl⟩ := hse hn ht
      rw [T.force_in H hn (Ioo_subset_Icc_self hI)]
      exact ht.choose_spec.2.gap t (Ioo_subset_Icc_self hI)
    · rw [force_out K]
      refine (G.off t fun k => K ?_).2
      obtain ⟨n, a, b, hn, ht, hI⟩ := inTour_tr G k
      obtain ⟨rfl, rfl⟩ := hse hn ht
      exact ⟨n, hn, hI⟩
  · funext u
    rw [G.complete]
    show _ = sInf {t | u < slowTrunk h (θ t)}
    simp only [hcl]
  · funext j
    refine Option.ext fun p => ?_
    obtain ⟨a, b⟩ := p
    rw [T.exc_iff H]
    constructor
    · intro hj
      obtain ⟨n, hn, tn⟩ := G.tours j a b hj
      obtain ⟨rfl, rfl⟩ := hse hn ⟨j, hj, tn⟩
      exact ⟨n, ⟨hn, G.names j _ _ hj⟩, rfl, rfl⟩
    · rintro ⟨n, ⟨hn, h1, h2⟩, rfl, rfl⟩
      obtain ⟨a, b, i, hi, ti⟩ := tr_exists G hn
      obtain ⟨rfl, rfl⟩ := hse hn ⟨i, hi, ti⟩
      obtain ⟨k1, k2⟩ := G.names i _ _ hi
      rcases lt_trichotomy i j with l | l | l
      · exact absurd k1 (h2 i l)
      · exact l ▸ hi
      · exact absurd h1 (k2 j l)

/-- **Q13, uniqueness.** -/
theorem TourUnique_of (h1 : S44.Q13_trunk) (h2 : S44.Q13_loops) (h4 : S44.Q13_slow) : S44.TourUnique := by
  filter_upwards [ae_ok h1 h2 h4] with h H g g' G G'
  obtain ⟨θ, C, e⟩ := eq_tourOf H G
  obtain ⟨θ', C', e'⟩ := eq_tourOf H G'
  obtain ⟨rfl, k⟩ := capacity_unique H C C'
  rw [e, e', k]

end CriticalFK.P462
