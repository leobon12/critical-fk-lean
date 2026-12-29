import CriticalFK.P114Protect
import CriticalFK.P114Post
import CriticalFK.P114Buffer

/-! P114: **L4.8a**: a protected prefix is inherited, from every state of the run. At rational times and at the times of
the cuts the field of the state is good (P4.6, L4.7); from any other time one goes back to a rational time shortly
before, where the same prefix is protected too. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Marks)
open P104 (Fine)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- The state at a quantum time. -/
def stq (γ : ℝ) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : Component S05.D := stateAt γ d g (completeAt γ d g t)

/-- What is used of one run. -/
structure Good (γ : ℝ) (d : MarkedD) (g : Geometry) : Prop where
  sub : Subcritical γ
  snd : Sound γ d g
  pos : ∀ t, Survives (pinchRun γ d g) t → (pinchRun γ d g).lengths.val t ∈ positiveSplits
  jmp : ∀ t i, Survives (pinchRun γ d g) t → sideValue (jump (pinchRun γ d g).lengths t) i ≠ 0 →
    ∃ n c, (pinchRun γ d g).offspring n = some c ∧ c.time = t
  rat : ∀ n, Survives (pinchRun γ d g) (rationalTime n) → Fine γ (kf γ (stq γ d g (rationalTime n)))
  cut : ∀ n c, (pinchRun γ d g).offspring n = some c → Survives (pinchRun γ d g) c.time → Fine γ (kf γ (stq γ d g c.time))

namespace Good

theorem val (R : Good γ d g) {t : ℝ≥0} (ht : Survives (pinchRun γ d g) t) :
    (pinchRun γ d g).lengths.val t = splitAt γ d g (completeAt γ d g t) := by
  have h1 := R.pos t ht
  change (lengthReadout γ d g).val t ∈ positiveSplits at h1
  show (lengthReadout γ d g).val t = _
  rw [lengthReadout_ne_two R.sub.2.2.ne] at h1 ⊢
  dsimp only at h1 ⊢
  split_ifs at h1 ⊢ with h
  · exact if_pos ht
  · exact absurd h1.1 (lt_irrefl _)

theorem rem {t : ℝ≥0} (ht : Survives (pinchRun γ d g) t) : (pinchRun γ d g).remaining t = some (stq γ d g t) := if_pos ht

theorem side_pos (R : Good γ d g) {t : ℝ≥0} (ht : Survives (pinchRun γ d g) t) (i : Bool) :
    0 < sideValue ((pinchRun γ d g).lengths.val t) i := by
  have h := R.pos t ht
  cases i
  · exact h.1
  · exact h.2

theorem mass_pos (R : Good γ d g) {t : ℝ≥0} (ht : Survives (pinchRun γ d g) t) : 0 < mass (stq γ d g t) := by
  have h := R.side_pos ht false
  rw [R.val ht] at h
  exact h.trans_le (side_le false)

theorem surv_le {s t : ℝ≥0} (ht : Survives (pinchRun γ d g) t) (hst : s ≤ t) : Survives (pinchRun γ d g) s :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht

/-- **A recorded cut between two completed times** has its quantum time in between. -/
theorem cut_between (R : Good γ d g) {s u : ℝ≥0} (hu : Survives (pinchRun γ d g) u) (hsu : s ≤ u) {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut γ d g n = some x) (h1 : completeAt γ d g s < x.time) (h2 : x.time ≤ completeAt γ d g u) :
    ∃ v ∈ Ioc s u, completeAt γ d g v = x.time ∧ ∃ c, (pinchRun γ d g).offspring n = some c ∧ c.time = v := by
  have hs := surv_le hu hsu
  have h3 : quantumClock γ d g x.time ≤ u := by rw [← R.snd.clock.at hu]; exact R.snd.clock.mono h2
  have h4 := R.snd.clock.after hs h1
  have hv := R.snd.clock.coe x.time
  have h5 : (quantumClock γ d g x.time).toNNReal ≤ u := by rw [← NNReal.coe_le_coe, hv]; exact h3
  refine ⟨(quantumClock γ d g x.time).toNNReal, ⟨by rw [← NNReal.coe_lt_coe, hv]; exact h4, h5⟩,
    R.snd.complete_at_cut hx (surv_le hu h5), pinchChild γ d g x, ?_, rfl⟩
  show (rawCut γ d g n).map _ = _; rw [hx]; rfl

/-- What is inherited from the state at `s` to the state at `u`. -/
structure Inh (γ : ℝ) (d : MarkedD) (g : Geometry) (i : Bool) (h : ℝ) (s u : ℝ≥0) : Prop where
  free : ¬ Touched γ d g i h (completeAt γ d g s) (completeAt γ d g u)
  rel : ∀ q ∈ Icc 0 h, rel d g (completeAt γ d g s) (completeAt γ d g u) ((stq γ d g u).prime i q) = (stq γ d g s).prime i q
  point : ∀ q ∈ Icc 0 h, (stq γ d g u).point i q = (stq γ d g s).point i q ∧
    primeAccess (stq γ d g u).chart ((stq γ d g u).prime i q) = primeAccess (stq γ d g s).chart ((stq γ d g s).prime i q)
  meas : prefixMeasure (stq γ d g s) i h = prefixMeasure (stq γ d g u) i h

/-- **From a good state.** -/
theorem inh_good (R : Good γ d g) {s t : ℝ≥0} {i : Bool} {h η : ℝ} (ht : Survives (pinchRun γ d g) t) (hh : 0 < h)
    (hp : Protected (pinchRun γ d g).lengths i s t h η) (F : Fine γ (kf γ (stq γ d g s))) {u : ℝ≥0} (hu : u ∈ Icc s t) :
    Inh γ d g i h s u := by
  obtain ⟨hst, hη, h0, hlow⟩ := hp
  have hsu := surv_le ht hu.2
  have hss := surv_le ht hst
  have hmono := P103.completeAt_mono γ d g hu.1 hsu
  rw [R.val hss] at h0
  have hfree : ¬ Touched γ d g i h (completeAt γ d g s) (completeAt γ d g u) := fun hT => by
    obtain ⟨n, x, hx, x1, x2, x3⟩ := shorten R.sub R.snd hmono F (show h < h + η by linarith) hh h0 hT
    obtain ⟨v, hv, e, c, hc, hcv⟩ := R.cut_between hsu hu.1 hx x1 x2
    have hsv := surv_le hsu hv.2
    have h4 := R.cut n c hc (by rw [hcv]; exact hsv)
    rw [hcv] at h4
    unfold stq at h4
    rw [e] at h4
    have h5 := x3 h4
    have h6 := hlow v ⟨hv.1, hv.2.trans hu.2⟩
    have h7 : apertureLow (pinchRun γ d g).lengths i v ≤ sideValue ((pinchRun γ d g).lengths.val v) i := min_le_right _ _
    rw [R.val hsv, e] at h7
    linarith
  obtain ⟨-, h2, h3⟩ := untouched (P107.sub4 R.sub) R.snd.marks R.snd.nice.gen.tame R.snd.nice.gen.full0 hmono F (R.mass_pos hsu) hh
    ((show h < h + η by linarith).trans_le (h0.trans (side_le i))) i (not_not.1 hfree)
  exact ⟨hfree, fun q hq => (h2 q hq).1, fun q hq => (h2 q hq).2, h3⟩

/-- Going back to an earlier good state. -/
theorem Inh.back (R : Good γ d g) {r s u : ℝ≥0} {i : Bool} {h : ℝ}
    (h1 : Inh γ d g i h r s) (h2 : Inh γ d g i h r u) (hrs' : completeAt γ d g r ≤ completeAt γ d g s) :
    (¬ Touched γ d g i h (completeAt γ d g s) (completeAt γ d g u)) ∧
    (∀ q ∈ Icc 0 h, (stq γ d g u).point i q = (stq γ d g s).point i q ∧
      primeAccess (stq γ d g u).chart ((stq γ d g u).prime i q) = primeAccess (stq γ d g s).chart ((stq γ d g s).prime i q)) ∧
    prefixMeasure (stq γ d g s) i h = prefixMeasure (stq γ d g u) i h := by
  refine ⟨fun hT => h2.free fun hdis => ?_, fun q hq => ⟨(h2.point q hq).1.trans (h1.point q hq).1.symm,
    (h2.point q hq).2.trans (h1.point q hq).2.symm⟩, h1.meas.symm.trans h2.meas⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hx⟩ := not_disjoint_iff.1 hT
  refine disjoint_left.1 hdis (mem_image_of_mem _ hq) ?_
  obtain ⟨c1, c2, c3, -⟩ := rel_spec R.snd.marks R.snd.nice.gen.tame R.snd.nice.gen.full0 hrs'
  have hn := prime_norm (γ := γ) R.snd.marks R.snd.nice.gen (completeAt γ d g s) i q
  rw [mem_closure_iff_seq_limit] at hx ⊢
  obtain ⟨z, hz, hzl⟩ := hx
  refine ⟨fun n => P114.rel d g (completeAt γ d g r) (completeAt γ d g s) (z n), fun n => ⟨c2 _ (hz n).1, ?_⟩, ?_⟩
  · obtain ⟨t, ht, e⟩ := (hz n).2
    refine ⟨t, ⟨hrs'.trans_lt ht.1, ht.2⟩, ?_⟩
    rw [e]
    exact c3 _ (mem_ball_zero_iff.1 (hz n).1).le
  · have := h1.rel q hq
    change _ = (stateAt γ d g (completeAt γ d g r)).prime i q at this
    rw [← this]
    exact (c1 _ (mem_closedBall_zero_iff.2 hn.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hzl, Eventually.of_forall fun n => Metric.ball_subset_closedBall (hz n).1⟩)

/-- **A protected prefix is inherited from every state.** -/
theorem inherit (R : Good γ d g) {s t : ℝ≥0} {i : Bool} {h η : ℝ} (ht : Survives (pinchRun γ d g) t) (hh : 0 < h)
    (hp : Protected (pinchRun γ d g).lengths i s t h η) {u : ℝ≥0} (hu : u ∈ Icc s t) :
    (¬ Touched γ d g i h (completeAt γ d g s) (completeAt γ d g u)) ∧
    (∀ q ∈ Icc 0 h, (stq γ d g u).point i q = (stq γ d g s).point i q ∧
      primeAccess (stq γ d g u).chart ((stq γ d g u).prime i q) = primeAccess (stq γ d g s).chart ((stq γ d g s).prime i q)) ∧
    prefixMeasure (stq γ d g s) i h = prefixMeasure (stq γ d g u) i h := by
  have hss := surv_le ht hp.1
  have direct : Fine γ (kf γ (stq γ d g s)) → _ := fun F => by
    have k := R.inh_good ht hh hp F hu
    exact (⟨k.free, k.point, k.meas⟩ : _ ∧ _ ∧ _)
  by_cases hcut : ∃ n c, (pinchRun γ d g).offspring n = some c ∧ c.time = s
  · obtain ⟨n, c, hc, e⟩ := hcut
    exact direct (e ▸ R.cut n c hc (e ▸ hss))
  by_cases hrat : ∃ n, rationalTime n = s
  · obtain ⟨n, e⟩ := hrat
    exact direct (e ▸ R.rat n (e ▸ hss))
  obtain ⟨hst, hη, h0, hlow⟩ := hp
  -- no jump at `s`
  have hj : sideValue (pre (pinchRun γ d g).lengths s) i = sideValue ((pinchRun γ d g).lengths.val s) i := by
    have h1 : sideValue (jump (pinchRun γ d g).lengths s) i = 0 := by
      by_contra k; exact hcut (R.jmp s i hss k)
    have h2 : sideValue (jump (pinchRun γ d g).lengths s) i =
        sideValue ((pinchRun γ d g).lengths.val s) i - sideValue (pre (pinchRun γ d g).lengths s) i := by cases i <;> rfl
    rw [h2] at h1; linarith
  have hs0 : 0 < s := pos_iff_ne_zero.2 fun k => by
    exact hrat ⟨Encodable.encode (0 : ℚ), by rw [k]; simp [rationalTime]⟩
  have hnear := near_low (pinchRun γ d g).lengths i (w := s) (l := h + η / 2) (by linarith) (fun _ => by rw [hj]; linarith)
  obtain ⟨l, hl, hl'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs0⟩ ⟨s + 1, lt_add_one s⟩).1 hnear
  obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hl'.1.1)
  set r := rationalTime n with hr
  have hrs : r ≤ s := hn.2.le
  have hlo : ∀ x ∈ Ico r s, h + η / 2 ≤ apertureLow (pinchRun γ d g).lengths i x := fun x hx =>
    hl'.2 ⟨hn.1.trans_le hx.1, hx.2.trans hl'.1.2⟩ hx.2.ne
  have hp' : Protected (pinchRun γ d g).lengths i r t h (η / 2) := by
    refine ⟨hrs.trans hst, by linarith, (hlo r ⟨le_rfl, hn.2⟩).trans (min_le_right _ _), fun x hx => ?_⟩
    rcases lt_trichotomy x s with k | k | k
    · exact hlo x ⟨hx.1.le, k⟩
    · rw [k]; unfold apertureLow; rw [hj, min_self]; linarith
    · have := hlow x ⟨k, hx.2⟩; linarith
  have hF := R.rat n (surv_le ht (hrs.trans hst))
  exact Inh.back R (R.inh_good ht hh hp' hF ⟨hrs, hst⟩) (R.inh_good ht hh hp' hF ⟨hrs.trans hu.1, hu.2⟩)
    (P103.completeAt_mono γ d g hrs hss)

/-- The clause of L4.8a for one run and all states. -/
theorem prefixes (R : Good γ d g) (S : ℕ → ℝ≥0) : PrefixInheritance (pinchRun γ d g) S := by
  intro n i t h η ht hh hp a ha u hu
  have hss := surv_le ht hp.1
  rw [rem hss] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨h1, h2, h3⟩ := R.inherit ht hh hp hu
  exact ⟨_, rem (surv_le ht hu.2), h2, not_not.1 h1, h3⟩

end Good

/-- **Almost every run is good.** -/
theorem ae_good (h1 : U4_4_exploration) (h2 : U4_4_strip) (h3 : U4_4_clock) (h4 : U4_4_stable) (h5 : ExplorationRegularity)
    (h6 : ExplorationReadout) (h7 : P4_6) (h8 : L4_7) (hγ : Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), Good γ p.1 p.2 := by
  obtain ⟨A, hA⟩ := P100.exists_nice hγ
  filter_upwards [ae_sound h1 h2 h3 h4 h5 h6 hγ, h5 γ hγ, h6 γ hγ, ae_all_iff.2 fun n => post_det h7 hγ hA (rationalTime n),
    post_jump h8 hγ hA, jump_states h5 h3 hγ] with z a1 a2 a3 a4 a5 a6
  obtain ⟨hX, hP, hreg⟩ := a2
  obtain ⟨T, -, hT⟩ := a6
  have hdead : ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ t, ¬ Survives (pinchRun γ p.1 p.2) t →
      (pinchRun γ p.1 p.2).lengths.val t = 0 := by
    filter_upwards [hreg] with p hp t ht
    exact (hp.2.2.2.2.2.2.1 t ht).2
  have b1 : ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ n, (pinchRun γ p.1 p.2).lengths.val (rationalTime n) ∈ positiveSplits →
      ∃ b, (pinchRun γ p.1 p.2).remaining (rationalTime n) = some b ∧ MoT.Anc6.ofStrip γ b.disk.1.1 ∈ A := by
    refine ae_all_iff.2 fun n => ?_
    have hms : MeasurableSet {e : E | ¬ Survives e (rationalTime n) → e.lengths.val (rationalTime n) = 0} := by
      have e1 : {e : E | ¬ Survives e (rationalTime n) → e.lengths.val (rationalTime n) = 0} =
          {e : E | Survives e (rationalTime n)} ∪ (fun e : E => e.lengths) ⁻¹' {w | w.val (rationalTime n) = 0} := by
        ext e; simp only [mem_ofPred_eq, mem_union, mem_preimage]; tauto
      rw [e1]
      exact (measurableSet_survives _).union (measurable_lengths
        (((measurable_pi_apply (rationalTime n)).comp measurable_subtype_coe) (measurableSet_singleton 0)))
    exact ae_of_ae_map hX (a4 n hP ((ae_map_iff hX hms).2 (hdead.mono fun p hp => hp _)))
  have b2 : ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ n, JumpStop (pinchExplorationLaw γ z) (T n) →
      (pinchRun γ p.1 p.2).lengths.val (T n (pinchRun γ p.1 p.2)) ∈ positiveSplits →
      ∃ b, (pinchRun γ p.1 p.2).remaining (T n (pinchRun γ p.1 p.2)) = some b ∧ MoT.Anc6.ofStrip γ b.disk.1.1 ∈ A := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : JumpStop (pinchExplorationLaw γ z) (T n)
    · filter_upwards [a5 (T n) hX hP hdead hn] with p hp _ using hp
    · exact ae_of_all _ fun p h => absurd h hn
  filter_upwards [a1, hreg, a3, b1, b2, hT] with p c1 c2 c3 c4 c5 c6
  obtain ⟨-, -, -, -, hpos, -, -, hon, -⟩ := c2
  refine ⟨hγ, c1, hpos, fun t i ht hj => ?_, fun n hn => ?_, fun n c hc hs => ?_⟩
  · obtain ⟨c, ⟨⟨n, hn⟩, e, -⟩, -⟩ := hon t i ht hj
    exact ⟨n, c, hn, e⟩
  · obtain ⟨b, hb, hbA⟩ := c4 n (hpos _ hn)
    rw [Good.rem hn] at hb
    obtain rfl := Option.some.inj hb
    exact hA.fine _ hbA
  · obtain ⟨m, hm, e⟩ := c6 n c hc hs (c3.2 n c hc).2.2.1
    have := c5 m hm
    rw [e] at this
    obtain ⟨b, hb, hbA⟩ := this (hpos _ hs)
    rw [Good.rem hs] at hb
    obtain rfl := Option.some.inj hb
    exact hA.fine _ hbA

/-- **L4.8a.** -/
theorem L4_8a_of (h1 : CriticalFK.S05.U4_4_exploration) (h2 : CriticalFK.S05.U4_4_strip) (h3 : CriticalFK.S05.U4_4_clock)
    (h4 : CriticalFK.S05.U4_4_stable) (h5 : CriticalFK.S05.ExplorationRegularity) (h6 : CriticalFK.S05.ExplorationReadout)
    (h7 : CriticalFK.S05.P4_6) (h8 : CriticalFK.S05.L4_7) : CriticalFK.S05.L4_8a := by
  intro γ hγ
  filter_upwards [ae_good h1 h2 h3 h4 h5 h6 h7 h8 hγ] with z hz S _
  filter_upwards [hz] with p hp using hp.prefixes _

end CriticalFK.P114
