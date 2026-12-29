import CriticalFK.P462Slow

/-! P462, 2: `tourOf` satisfies the specification (`Q13_tour`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {h : HField} {θ : ℝ≥0 → ℝ≥0} {W : ℝ≥0 → ℝ}

theorem exists_rational {a b : ℝ≥0} (hab : a < b) : ∃ j, S05.rationalTime j ∈ Ioo a b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  refine ⟨Encodable.encode q, ?_⟩
  have h0 : (0 : ℝ) ≤ q := a.2.trans h1.le
  have e : ((S05.rationalTime (Encodable.encode q) : ℝ≥0) : ℝ) = q := by
    simp [S05.rationalTime, h0]
  exact ⟨NNReal.coe_lt_coe.1 (by rw [e]; exact h1), NNReal.coe_lt_coe.1 (by rw [e]; exact h2)⟩

/-- A time change. -/
structure Tc (θ : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous θ
  mono : StrictMono θ
  zero : θ 0 = 0
  top : Tendsto θ atTop atTop

theorem Tc.surj (T : Tc θ) (r : ℝ≥0) : ∃ t, θ t = r := by
  obtain ⟨M, hM⟩ := (T.top.eventually_ge_atTop r).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (bot_le : 0 ≤ M) T.cont.continuousOn
    (show r ∈ Icc (θ 0) (θ M) from ⟨by rw [T.zero]; exact bot_le, hM⟩)
  exact ⟨t, ht⟩

theorem Tc.back_le (T : Tc θ) {r : ℝ} {t : ℝ≥0} : backTime θ r ≤ t ↔ r ≤ θ t := by
  obtain ⟨M, hM⟩ := (T.top.eventually_ge_atTop r.toNNReal).exists
  have hne : {t | r ≤ θ t}.Nonempty := ⟨M, (Real.le_coe_toNNReal r).trans (NNReal.coe_le_coe.2 hM)⟩
  have hcl : IsClosed {t | r ≤ θ t} := isClosed_le continuous_const (NNReal.continuous_coe.comp T.cont)
  refine ⟨fun H => ?_, fun H => csInf_le (OrderBot.bddBelow _) H⟩
  exact le_trans (hcl.csInf_mem hne (OrderBot.bddBelow _) : r ≤ θ (backTime θ r))
    (NNReal.coe_le_coe.2 (T.mono.monotone H))

theorem Tc.at_back (T : Tc θ) {r : ℝ} (hr : 0 ≤ r) : (θ (backTime θ r) : ℝ) = r := by
  obtain ⟨t, ht⟩ := T.surj r.toNNReal
  have e : (θ t : ℝ) = r := by rw [ht]; exact Real.coe_toNNReal r hr
  refine le_antisymm ?_ (T.back_le.1 le_rfl)
  exact (NNReal.coe_le_coe.2 (T.mono.monotone (T.back_le.2 e.ge))).trans e.le

theorem IsCapacity.tc (C : IsCapacity h θ W) : Tc θ := ⟨C.1, C.2.1, C.2.2.1, C.2.2.2.1⟩

theorem Tc.start_eq (T : Tc θ) (n : ℕ) : (θ (tourStart h θ n) : ℝ) = slowBefore h (contact h n) := T.at_back (before_nn _ _)
theorem Tc.end_eq (T : Tc θ) (n : ℕ) : (θ (tourEnd h θ n) : ℝ) = slowAfter h (contact h n) := T.at_back (after_nn _ _)

theorem Tc.start_le (T : Tc θ) {n : ℕ} {t : ℝ≥0} : tourStart h θ n ≤ t ↔ slowBefore h (contact h n) ≤ θ t := T.back_le
theorem Tc.le_end (T : Tc θ) {n : ℕ} {t : ℝ≥0} : t ≤ tourEnd h θ n ↔ (θ t : ℝ) ≤ slowAfter h (contact h n) := by
  rw [← T.end_eq n, NNReal.coe_le_coe, T.mono.le_iff_le]
theorem Tc.start_lt (T : Tc θ) {n : ℕ} {t : ℝ≥0} : tourStart h θ n < t ↔ slowBefore h (contact h n) < θ t := by
  rw [← T.start_eq n, NNReal.coe_lt_coe, T.mono.lt_iff_lt]
theorem Tc.lt_end (T : Tc θ) {n : ℕ} {t : ℝ≥0} : t < tourEnd h θ n ↔ (θ t : ℝ) < slowAfter h (contact h n) := by
  rw [← T.end_eq n, NNReal.coe_lt_coe, T.mono.lt_iff_lt]

theorem Tc.lt (T : Tc θ) (H : Ok h) {n : ℕ} (hn : Met h n) : tourStart h θ n < tourEnd h θ n := by
  rw [T.lt_end, T.start_eq, H.after_eq hn]
  linarith [pauseLen_pos n]

theorem Tc.clock (T : Tc θ) {n : ℕ} {t : ℝ≥0} (ht : t ∈ Icc (tourStart h θ n) (tourEnd h θ n)) :
    slowTrunk h (θ t) = contact h n := st_eq (T.start_le.1 ht.1) (T.le_end.1 ht.2)

theorem Tc.of_clock (T : Tc θ) {n : ℕ} {t : ℝ≥0} (ht : slowTrunk h (θ t) = contact h n) :
    t ∈ Icc (tourStart h θ n) (tourEnd h θ n) :=
  ⟨T.start_le.2 (ht ▸ before_st_le h (θ t)), T.le_end.2 (ht ▸ le_after_st h (θ t))⟩

theorem Tc.same (T : Tc θ) (H : Ok h) {n m : ℕ} (hn : Met h n) (hm : Met h m) {t : ℝ≥0}
    (h1 : t ∈ Icc (tourStart h θ n) (tourEnd h θ n)) (h2 : t ∈ Icc (tourStart h θ m) (tourEnd h θ m)) : n = m :=
  H.contact_inj hn hm ((T.clock h1).symm.trans (T.clock h2))

theorem Tc.names_eq (T : Tc θ) (H : Ok h) {j n m : ℕ} (hn : Names h θ j n) (hm : Names h θ j m) : n = m :=
  T.same H hn.1 hm.1 (Ioo_subset_Icc_self hn.2.1) (Ioo_subset_Icc_self hm.2.1)

theorem Tc.exc_iff (T : Tc θ) (H : Ok h) {j : ℕ} {a b : ℝ≥0} : (tourOf h θ W).excursion j = some (a, b) ↔
    ∃ n, Names h θ j n ∧ a = tourStart h θ n ∧ b = tourEnd h θ n := by
  constructor
  · intro e
    by_cases hx : ∃ n, Names h θ j n
    · have e' : (tourOf h θ W).excursion j = some (tourStart h θ (Nat.find hx), tourEnd h θ (Nat.find hx)) :=
        dite_eq_left hx
      rw [e'] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨_, Nat.find_spec hx, e.1.symm, e.2.symm⟩
    · have e' : (tourOf h θ W).excursion j = none := dite_eq_right hx
      rw [e'] at e; simp at e
  · rintro ⟨n, hn, rfl, rfl⟩
    have hx : ∃ n, Names h θ j n := ⟨n, hn⟩
    have e' : (tourOf h θ W).excursion j = some (tourStart h θ (Nat.find hx), tourEnd h θ (Nat.find hx)) :=
      dite_eq_left hx
    rw [e', T.names_eq H (Nat.find_spec hx) hn]

theorem Tc.named (T : Tc θ) (H : Ok h) {n : ℕ} (hn : Met h n) : ∃ j, Names h θ j n := by
  have hx := exists_rational (T.lt H hn)
  exact ⟨Nat.find hx, hn, Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩

theorem Tc.inTour_iff (T : Tc θ) (H : Ok h) {t : ℝ≥0} : InTour (tourOf h θ W) t ↔
    ∃ n, Met h n ∧ t ∈ Ioo (tourStart h θ n) (tourEnd h θ n) := by
  constructor
  · rintro ⟨j, a, b, hj, ht⟩
    obtain ⟨n, hn, rfl, rfl⟩ := (T.exc_iff H).1 hj
    exact ⟨n, hn.1, ht⟩
  · rintro ⟨n, hn, ht⟩
    obtain ⟨j, hj⟩ := T.named H hn
    exact ⟨j, _, _, (T.exc_iff H).2 ⟨n, hj, rfl, rfl⟩, ht⟩

/-- The gap. -/
theorem Tc.force_in (T : Tc θ) (H : Ok h) {n : ℕ} (hn : Met h n) {t : ℝ≥0}
    (ht : t ∈ Icc (tourStart h θ n) (tourEnd h θ n)) : (tourOf h θ W).force t = W t - turn h n *
      Real.sqrt (min ((t : ℝ) - tourStart h θ n) (tourEnd h θ n - t)) := by
  by_cases hx : ∃ m, Met h m ∧ t ∈ Ioo (tourStart h θ m) (tourEnd h θ m)
  · have e : Nat.find hx = n := T.same H (Nat.find_spec hx).1 hn (Ioo_subset_Icc_self (Nat.find_spec hx).2) ht
    have e' : (tourOf h θ W).force t = W t - turn h (Nat.find hx) * Real.sqrt (min ((t : ℝ) -
        tourStart h θ (Nat.find hx)) (tourEnd h θ (Nat.find hx) - t)) := by
      show W t - _ = _
      rw [dite_eq_left hx]
    rw [e', e]
  · have e' : (tourOf h θ W).force t = W t - 0 := by
      show W t - _ = _
      rw [dite_eq_right hx]
    have hn' : t ∉ Ioo (tourStart h θ n) (tourEnd h θ n) := fun k => hx ⟨n, hn, k⟩
    have h1 : (tourStart h θ n : ℝ) ≤ t := ht.1
    have h2 : (t : ℝ) ≤ tourEnd h θ n := ht.2
    have h3 : Real.sqrt (min ((t : ℝ) - tourStart h θ n) (tourEnd h θ n - t)) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos (min_le_iff.2 ?_)
      by_contra hc
      push Not at hc
      exact hn' ⟨NNReal.coe_lt_coe.1 (by linarith [hc.1]), NNReal.coe_lt_coe.1 (by linarith [hc.2])⟩
    rw [e', h3, mul_zero]

theorem force_out {t : ℝ≥0} (ht : ¬ ∃ n, Met h n ∧ t ∈ Ioo (tourStart h θ n) (tourEnd h θ n)) :
    (tourOf h θ W).force t = W t := by
  show W t - _ = _
  rw [dite_eq_right ht, sub_zero]

theorem abs_turn (n : ℕ) : |(turn h n : ℝ)| = 1 := by rcases turn_eq h n with e | e <;> simp [e]

/-- The gap is continuous, also where infinitely many tours accumulate. -/
theorem Tc.force_cont (T : Tc θ) (H : Ok h) (hW : Continuous W) : Continuous (tourOf h θ W).force := by
  have key : Continuous fun t => W t - (tourOf h θ W).force t := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : ∃ n, Met h n ∧ t ∈ Ioo (tourStart h θ n) (tourEnd h θ n)
    · obtain ⟨n, hn, hI⟩ := ht
      have e : (fun t : ℝ≥0 => (turn h n : ℝ) * Real.sqrt (min ((t : ℝ) - tourStart h θ n) (tourEnd h θ n - t))) =ᶠ[𝓝 t]
          fun t => W t - (tourOf h θ W).force t := by
        filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs
        rw [T.force_in H hn (Ioo_subset_Icc_self hs)]; ring
      refine ContinuousAt.congr (Continuous.continuousAt ?_) e
      fun_prop
    · have h0 : W t - (tourOf h θ W).force t = 0 := by rw [force_out ht, sub_self]
      show Tendsto _ _ (𝓝 (W t - (tourOf h θ W).force t))
      rw [h0]
      have hb : ∀ s : ℝ≥0, |W s - (tourOf h θ W).force s| ≤ Real.sqrt |(s : ℝ) - t| := by
        intro s
        by_cases hs : ∃ n, Met h n ∧ s ∈ Ioo (tourStart h θ n) (tourEnd h θ n)
        · obtain ⟨n, hn, hI⟩ := hs
          rw [T.force_in H hn (Ioo_subset_Icc_self hI), sub_sub_cancel, abs_mul, abs_turn, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          rcases le_or_gt t (tourStart h θ n) with k | k
          · refine (min_le_left _ _).trans (le_trans ?_ (le_abs_self _))
            have : (t : ℝ) ≤ tourStart h θ n := k
            linarith
          · have k2 : tourEnd h θ n ≤ t := not_lt.1 fun k' => ht ⟨n, hn, k, k'⟩
            refine (min_le_right _ _).trans (le_trans ?_ (neg_abs_le _ |> fun h => (neg_le.1 h)))
            have : (tourEnd h θ n : ℝ) ≤ t := k2
            linarith
        · rw [force_out hs, sub_self, abs_zero]; exact Real.sqrt_nonneg _
      refine squeeze_zero_norm hb ?_
      have hc : Continuous fun s : ℝ≥0 => Real.sqrt |(s : ℝ) - t| := by fun_prop
      have := hc.tendsto t
      simpa using this
  have e : (tourOf h θ W).force = fun t => W t - (W t - (tourOf h θ W).force t) := by funext t; ring
  rw [e]; exact hW.sub key

theorem Winds.comp {f F : ℝ≥0 → ℂ} {a b a' b' : ℝ≥0} {z : ℂ} {k : ℤ} (hw : Winds f a' b' z k) {ρ : ℝ≥0 → ℝ≥0}
    (hρ : ContinuousOn ρ (Icc a b)) (hm : MapsTo ρ (Icc a b) (Icc a' b')) (h0 : ρ a = a') (h1 : ρ b = b')
    (e : ∀ t ∈ Icc a b, F t = f (ρ t)) : Winds F a b z k := by
  obtain ⟨φ, h2, h3, h4⟩ := hw
  refine ⟨φ ∘ ρ, h2.comp hρ hm, fun t ht => ?_, ?_⟩
  · rw [e t ht]; exact h3 _ (hm ht)
  · simp only [Function.comp_apply]; rw [h0, h1]; exact h4

/-- **One tour.** -/
theorem Tc.tours (T : Tc θ) (H : Ok h) {n : ℕ} (hn : Met h n) :
    Tours h (tourOf h θ W) n (tourStart h θ n) (tourEnd h θ n) := by
  obtain ⟨-, -, h0, h1, h2, h3, h4⟩ := H.loop n hn
  set a := tourStart h θ n
  set b := tourEnd h θ n
  have hlt : a < b := T.lt H hn
  have hp := pauseLen_pos n
  let ρ : ℝ≥0 → ℝ := fun t => ((θ t : ℝ) - slowBefore h (contact h n)) / pauseLen n
  have hf : ∀ t ∈ Icc a b, (tourOf h θ W).full t = loopRun h n (ρ t) := fun t ht => H.slow_loop hn (T.clock ht)
  have ha : ρ a = 0 := by show (_ - _) / _ = _; rw [T.start_eq, sub_self, zero_div]
  have hb : ρ b = 1 := by
    show (_ - _) / _ = _
    rw [T.end_eq, H.after_eq hn, add_sub_cancel_left, div_self hp.ne']
  have hmono : StrictMono ρ := fun s t hst => by
    have : (θ s : ℝ) < θ t := T.mono hst
    exact div_lt_div_of_pos_right (by linarith) hp
  have hc : Continuous ρ := by have := T.cont; fun_prop
  have hm : MapsTo ρ (Icc a b) (Icc 0 1) := fun t ht => ⟨ha ▸ hmono.monotone ht.1, hb ▸ hmono.monotone ht.2⟩
  have hs : ρ '' Icc a b = Icc 0 1 := by
    refine subset_antisymm hm.image_subset ?_
    have := intermediate_value_Icc hlt.le hc.continuousOn
    rwa [ha, hb] at this
  refine ⟨hlt, fun t ht => T.clock ht, ?_, ?_, ?_, fun z hz => ?_, fun t ht => T.force_in H hn ht⟩
  · rw [hf a ⟨le_rfl, hlt.le⟩, hf b ⟨hlt.le, le_rfl⟩, ha, hb, h1]
  · intro s hs t ht e
    rw [hf s (Ico_subset_Icc_self hs), hf t (Ico_subset_Icc_self ht)] at e
    have hin : ∀ s ∈ Ico a b, ρ s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨ha ▸ hmono.monotone hs.1, hb ▸ hmono hs.2⟩
    exact hmono.injective (h2 (hin s hs) (hin t ht) e)
  · rw [← h3, ← hs, image_image]
    exact image_congr hf
  · refine Winds.comp (h4 z hz) (ρ := fun t => (ρ t).toNNReal) (by fun_prop) (fun t ht => ?_) (by simp [ha]) (by simp [hb])
      fun t ht => ?_
    · obtain ⟨k0, k1⟩ := hm ht
      exact ⟨bot_le, by simpa using k1⟩
    · rw [hf t ht, Real.coe_toNNReal _ (hm ht).1]

/-- **`tourOf` satisfies the specification**, for every good sample. -/
theorem isTour_of (H : Ok h) (C : IsCapacity h θ W) : IsTour h (tourOf h θ W) ∧ Steady (tourOf h θ W) := by
  have T := IsCapacity.tc C
  obtain ⟨-, -, -, -, hW, hW0, hg⟩ := C
  have hfull : Continuous (tourOf h θ W).full := H.sc.comp T.cont
  refine ⟨?_, hfull, H.trunk, hW, T.force_cont H hW⟩
  refine ⟨⟨hW, hW0⟩, ⟨hfull, fun t => H.im _⟩, hg, H.far.comp T.top, fun _ => rfl,
    ⟨H.tc.comp T.cont, (st_mono h).comp T.mono.monotone, ?_, (st_tendsto h).comp T.top⟩, fun _ => rfl, fun t ht => ?_,
    fun s t hst e => ?_, fun j a b hj => ?_, fun j a b hj => ?_, fun n hn => ?_⟩
  · show slowTrunk h (θ 0) = 0
    rw [T.zero, st_zero]
  · rw [T.inTour_iff H] at ht
    refine ⟨?_, force_out ht⟩
    show slow h (θ t) = trunkAt h (slowTrunk h (θ t))
    by_cases hx : ∃ n, Met h n ∧ contact h n = slowTrunk h (θ t)
    · obtain ⟨n, hn, e⟩ := hx
      have hI := T.of_clock e.symm
      rw [← e]
      refine H.slow_end ?_
      rcases eq_or_lt_of_le hI.1 with k | k
      · left; rw [← k, T.start_eq]
      · right
        have : t = tourEnd h θ n := (eq_or_lt_of_le hI.2).resolve_right fun k' => ht ⟨n, hn, k, k'⟩
        rw [this, T.end_eq]
    · exact slow_trunk hx
  · have e' : slowTrunk h (θ s) = slowTrunk h (θ t) := e
    have hx : ∃ n, Met h n ∧ contact h n = slowTrunk h (θ s) := by
      by_contra hc
      have h1 := after_eq_of_not hc
      have h2 := before_st_le h (θ s)
      have h3 := le_after_st h (θ t)
      rw [← e', h1] at h3
      have : (θ s : ℝ) < θ t := T.mono hst
      linarith
    obtain ⟨n, hn, k⟩ := hx
    obtain ⟨j, hj⟩ := T.named H hn
    exact ⟨j, _, _, (T.exc_iff H).2 ⟨n, hj, rfl, rfl⟩, (T.of_clock k.symm).1, (T.of_clock (k.trans e').symm).2⟩
  · obtain ⟨n, hn, rfl, rfl⟩ := (T.exc_iff H).1 hj
    exact hn.2
  · obtain ⟨n, hn, rfl, rfl⟩ := (T.exc_iff H).1 hj
    exact ⟨n, hn.1, T.tours H hn.1⟩
  · obtain ⟨j, hj⟩ := T.named H hn
    refine ⟨j, ⟨_, _, (T.exc_iff H).2 ⟨n, hj, rfl, rfl⟩, T.tours H hn⟩, ?_⟩
    rintro i ⟨a, b, hi, ht⟩
    obtain ⟨m, hm, rfl, rfl⟩ := (T.exc_iff H).1 hi
    have h1 := ht.still (tourStart h θ m) ⟨le_rfl, ht.lt.le⟩
    have h2 : slowTrunk h (θ (tourStart h θ m)) = contact h m := T.clock ⟨le_rfl, ht.lt.le⟩
    have : m = n := H.contact_inj hm.1 hn (h2.symm.trans h1)
    subst this
    rcases lt_trichotomy i j with l | l | l
    · exact absurd hm.2.1 (hj.2.2 i l)
    · exact l
    · exact absurd hj.2.1 (hm.2.2 j l)

/-- **Q13, the geometry.** -/
theorem Q13_tour_of (h1 : S44.Q13_trunk) (h2 : S44.Q13_loops) (h4 : S44.Q13_slow) : S44.Q13_tour :=
  (ae_ok h1 h2 h4).mono fun _ H _ _ C => isTour_of H C

end CriticalFK.P462
