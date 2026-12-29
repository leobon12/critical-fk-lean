import CriticalFK.P106Exc

/-! P114: the zeros of the gap of almost every branch, and its excursions. Sample facts from
`U4_4_exploration`, carried to the law of the geometry by null measurable projections. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P106 (Gen Ok Wn En has ends exc_iff)

/-- The zeros of the gap. -/
def Zg (g : Geometry) : Set ℝ≥0 := {t | g.driver t = g.force t}

/-- What is used of a branch. -/
structure Nice (g : Geometry) : Prop where
  gen : Gen g
  fc : Continuous g.force
  loop : ∀ n a b, g.excursion n = some (a, b) → (a < b ∧ a ∈ Zg g ∧ b ∈ Zg g) ∧ (∀ u ∈ Ioo a b, u ∉ Zg g) ∧
    ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s < t → g.full s ≠ g.full t
  cover : ∀ u, u ∉ Zg g → ∃ n a b, g.excursion n = some (a, b) ∧ a < u ∧ u < b
  thin : ∀ n : ℕ, 0 < rationalTime n → rationalTime n ∉ Zg g

theorem Nice.closed {g : Geometry} (h : Nice g) : IsClosed (Zg g) := isClosed_eq h.gen.cont h.fc

/-! ### One sample -/

theorem start_mem {w : RadialPath} (h0 : w 0 = 0) (u : ℝ≥0) : excursionStart w u ≤ u ∧ w (excursionStart w u) = 0 ∧
    ∀ s, excursionStart w u < s → s ≤ u → w s ≠ 0 := by
  have hc : IsClosed {s | s ≤ u ∧ w s = 0} := isClosed_Iic.inter (isClosed_eq w.continuous continuous_const)
  have hb : BddAbove {s | s ≤ u ∧ w s = 0} := ⟨u, fun s hs => hs.1⟩
  have h1 := hc.csSup_mem ⟨0, zero_le, h0⟩ hb
  exact ⟨h1.1, h1.2, fun s hs hsu hw => absurd (le_csSup hb ⟨hsu, hw⟩) (not_le.2 hs)⟩

theorem end_mem {w : RadialPath} {u v : ℝ≥0} (huv : u ≤ v) (hv : w v = 0) : u ≤ excursionEnd w u ∧ w (excursionEnd w u) = 0 ∧
    ∀ s, u ≤ s → s < excursionEnd w u → w s ≠ 0 := by
  have hc : IsClosed {s | u ≤ s ∧ w s = 0} := isClosed_Ici.inter (isClosed_eq w.continuous continuous_const)
  have h1 := hc.csInf_mem ⟨v, huv, hv⟩ (OrderBot.bddBelow _)
  exact ⟨h1.1, h1.2, fun s hs hsu hw => absurd (show excursionEnd w u ≤ s from
    csInf_le (OrderBot.bddBelow _) (show s ∈ {s | u ≤ s ∧ w s = 0} from ⟨hs, hw⟩)) (not_le.2 hsu)⟩

/-- An excursion which is a loop comes back to zero. -/
theorem exc_spec {w : RadialPath} (h0 : w 0 = 0) {u : ℝ≥0} (hu : 0 < w u) (hl : excursionStart w u < excursionEnd w u) :
    excursionStart w u < u ∧ u < excursionEnd w u ∧ w (excursionStart w u) = 0 ∧ w (excursionEnd w u) = 0 ∧
      ∀ s ∈ Ioo (excursionStart w u) (excursionEnd w u), w s ≠ 0 := by
  obtain ⟨a1, a2, a3⟩ := start_mem h0 u
  obtain ⟨v, hv1, hv2⟩ : ∃ v, u ≤ v ∧ w v = 0 := by
    by_contra k
    push Not at k
    have : {s | u ≤ s ∧ w s = 0} = ∅ := eq_empty_of_forall_notMem fun s hs => k s hs.1 hs.2
    rw [show excursionEnd w u = 0 by unfold excursionEnd; rw [this]; simp] at hl
    exact absurd hl (not_lt.2 zero_le)
  obtain ⟨b1, b2, b3⟩ := end_mem hv1 hv2
  refine ⟨lt_of_le_of_ne a1 fun k => ?_, lt_of_le_of_ne b1 fun k => ?_, a2, b2, fun s hs => ?_⟩
  · rw [k] at a2; exact hu.ne' a2
  · rw [← k] at b2; exact hu.ne' b2
  · rcases le_total s u with k | k
    · exact a3 s hs.1 k
    · exact b3 s k hs.2

theorem gap_zero {κ : ℝ} (hκ : 0 < κ) {b : BranchSample} (hb : ∀ t, 0 ≤ b.1 t) (t : ℝ≥0) :
    t ∈ Zg (branchGeometry κ b) ↔ b.1 t = 0 := by
  have h1 : branchDriver κ b t = branchForce κ b t ↔ signedGap b t = 0 := by
    unfold branchDriver
    rw [add_eq_left, mul_eq_zero, or_iff_right (Real.sqrt_pos.2 hκ).ne']
  show branchDriver κ b t = branchForce κ b t ↔ _
  rw [h1, ← abs_eq_zero, P106.gap_abs, Real.sqrt_eq_zero (hb t)]

/-! ### No zero at a fixed time -/

theorem bessel_ne {δ : ℝ} (hδ : 0 < δ) {P : Measure RadialPath} (h : IsSquaredBessel δ P) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂P, w t ≠ 0 := by
  have := h.1
  have hm : MeasurableSet {w : RadialPath | w t = 0} := (P105.meas_eval t) (measurableSet_singleton 0)
  have key : ∀ q : ℝ, 0 ≤ q → P.real {w | w t = 0} ≤ (1 + 2 * q * t) ^ (-δ / 2) := fun q hq => by
    have h1 := h.2.2 0 t zero_le univ (@MeasurableSet.univ _ (radialPast 0)) q hq
    rw [setIntegral_univ, setIntegral_univ, NNReal.coe_zero, sub_zero] at h1
    have h2 : ∫ w, (1 + 2 * q * (t : ℝ)) ^ (-δ / 2) * Real.exp (-q * w 0 / (1 + 2 * q * t)) ∂P = (1 + 2 * q * (t : ℝ)) ^ (-δ / 2) := by
      have : ∀ᵐ w ∂P, (1 + 2 * q * (t : ℝ)) ^ (-δ / 2) * Real.exp (-q * w 0 / (1 + 2 * q * t)) = (1 + 2 * q * (t : ℝ)) ^ (-δ / 2) := by
        filter_upwards [h.2.1] with w hw
        rw [hw.1]; simp
      rw [integral_congr_ae this]; simp
    rw [h2] at h1
    rw [← h1, ← integral_indicator_one hm]
    refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hm) ?_ ?_
    · refine Integrable.of_bound (C := 1) (((P105.meas_eval t).const_mul (-q)).exp).aestronglyMeasurable ?_
      filter_upwards [h.2.1] with w hw
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      nlinarith [hw.2 t]
    · refine ae_of_all _ fun w => ?_
      by_cases hw : w t = 0
      · simp [indicator, hw]
      · simp only [indicator, mem_ofPred_eq, hw, ite_false]; positivity
  have hlim : Tendsto (fun q : ℝ => (1 + 2 * q * (t : ℝ)) ^ (-δ / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ => 1 + 2 * q * (t : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_id.const_mul_atTop two_pos).atTop_mul_const (NNReal.coe_pos.2 ht))
    have := (tendsto_rpow_neg_atTop (y := δ / 2) (by positivity)).comp h1
    refine this.congr fun q => ?_
    show _ ^ (-(δ / 2)) = _
    rw [neg_div]
  have h0 : P.real {w | w t = 0} ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono key)
  have h1 : P {w | w t = 0} = 0 := by
    have := le_antisymm h0 measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 this
  exact ae_iff.2 (by simpa using h1)

/-! ### The law of the geometry -/

open scoped Classical in
/-- The gap, made continuous. -/
def Gn (g : Geometry) : ℝ≥0 → ℝ := if Ok g ∧ Continuous g.force then fun t => g.driver t - g.force t else 0

theorem Gn_cont (g : Geometry) : Continuous (Gn g) := by
  unfold Gn; split_ifs with h
  · exact h.1.2.2.1.sub h.2
  · exact continuous_zero

theorem Gn_meas : Measurable fun p : Geometry × ℝ≥0 => Gn p.1 p.2 := by
  classical
  have h1 : ∀ t, Measurable fun g => Gn g t := fun t => by
    have : (fun g => Gn g t) = fun g => if Ok g ∧ Continuous g.force then g.driver t - g.force t else 0 := by
      ext g; unfold Gn; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (P106.measurableSet_ok.inter P106.measurableSet_force)
      ((P106.measurable_driver t).sub (P106.measurable_force t)) measurable_const
  have h2 : Measurable (Function.uncurry fun (t : ℝ≥0) (g : Geometry) => Gn g t) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => Gn_cont g) h1
  exact h2.comp measurable_swap

theorem Gn_zero {g : Geometry} (h : Ok g) (h' : Continuous g.force) {t : ℝ≥0} : Gn g t = 0 ↔ t ∈ Zg g := by
  unfold Gn; rw [if_pos ⟨h, h'⟩]; exact sub_eq_zero

def BadLoop (n : ℕ) : Set (Geometry × (ℝ≥0 × ℝ≥0)) :=
  {p | has n p.1 ∧ (¬ ((ends n p.1).1 < (ends n p.1).2 ∧ Gn p.1 (ends n p.1).1 = 0 ∧ Gn p.1 (ends n p.1).2 = 0) ∨
    ((ends n p.1).1 < p.2.1 ∧ p.2.1 < (ends n p.1).2 ∧ Gn p.1 p.2.1 = 0) ∨
    ((ends n p.1).1 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < (ends n p.1).2 ∧ En p.1 p.2.1 = En p.1 p.2.2))}

theorem BadLoop_meas (n : ℕ) : MeasurableSet (BadLoop n) := by
  have e1 : Measurable fun p : Geometry × (ℝ≥0 × ℝ≥0) => (ends n p.1).1 := (P106.ends_meas n).fst.comp measurable_fst
  have e2 : Measurable fun p : Geometry × (ℝ≥0 × ℝ≥0) => (ends n p.1).2 := (P106.ends_meas n).snd.comp measurable_fst
  have s1 : Measurable fun p : Geometry × (ℝ≥0 × ℝ≥0) => p.2.1 := measurable_snd.fst
  have s2 : Measurable fun p : Geometry × (ℝ≥0 × ℝ≥0) => p.2.2 := measurable_snd.snd
  have z : ∀ {f : Geometry × (ℝ≥0 × ℝ≥0) → ℝ≥0}, Measurable f → MeasurableSet {p | Gn p.1 (f p) = 0} := fun hf =>
    (Gn_meas.comp (measurable_fst.prodMk hf)) (measurableSet_singleton 0)
  refine ((P106.has_meas n).preimage measurable_fst).inter ((((measurableSet_lt e1 e2).inter ((z e1).inter (z e2))).compl).union
    (((measurableSet_lt e1 s1).inter ((measurableSet_lt s1 e2).inter (z s1))).union
      ((measurableSet_le e1 s1).inter ((measurableSet_lt s1 s2).inter ((measurableSet_lt s2 e2).inter
        (measurableSet_eq_fun (P106.En_meas' measurable_fst s1) (P106.En_meas' measurable_fst s2)))))))

def BadCover : Set (Geometry × ℝ≥0) :=
  {p | Gn p.1 p.2 ≠ 0 ∧ ∀ n, ¬ (has n p.1 ∧ (ends n p.1).1 < p.2 ∧ p.2 < (ends n p.1).2)}

theorem BadCover_meas : MeasurableSet BadCover := by
  have : BadCover = {p | Gn p.1 p.2 = 0}ᶜ ∩ ⋂ n, ({p : Geometry × ℝ≥0 | has n p.1} ∩
      ({p | (ends n p.1).1 < p.2} ∩ {p | p.2 < (ends n p.1).2}))ᶜ := by
    ext p; simp only [BadCover, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter]
  rw [this]
  exact (Gn_meas (measurableSet_singleton 0)).compl.inter (MeasurableSet.iInter fun n =>
    (((P106.has_meas n).preimage measurable_fst).inter
      ((measurableSet_lt ((P106.ends_meas n).fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((P106.ends_meas n).snd.comp measurable_fst)))).compl)

theorem nice_iff (g : Geometry) : Nice g ↔ Gen g ∧ Continuous g.force ∧ (∀ n, ¬ ∃ q, (g, q) ∈ BadLoop n) ∧
    (¬ ∃ q, (g, q) ∈ BadCover) ∧ ∀ n : ℕ, 0 < rationalTime n → Gn g (rationalTime n) ≠ 0 := by
  constructor
  · intro h
    have hok : Ok g := ⟨h.gen.tame, h.gen.full0, h.gen.cont, h.gen.zero⟩
    have hz : ∀ {t}, Gn g t = 0 ↔ t ∈ Zg g := Gn_zero hok h.fc
    refine ⟨h.gen, h.fc, fun n => ?_, ?_, fun n hn k => h.thin n hn (hz.1 k)⟩
    · rintro ⟨⟨s, t⟩, hh, hq⟩
      obtain ⟨l1, l2, l3⟩ := h.loop n _ _ (exc_iff.2 ⟨hh, rfl, rfl⟩)
      rcases hq with hq | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3, q4⟩
      · exact hq ⟨l1.1, hz.2 l1.2.1, hz.2 l1.2.2⟩
      · exact l2 s ⟨q1, q2⟩ (hz.1 q3)
      · simp only [P106.En_eq hok] at q4
        exact l3 s ⟨q1, q2.trans q3⟩ t ⟨q1.trans q2.le, q3⟩ q2 q4
    · rintro ⟨u, q1, q2⟩
      obtain ⟨n, a, b, h1, h2, h3⟩ := h.cover u fun k => q1 (hz.2 k)
      obtain ⟨k1, k2, k3⟩ := exc_iff.1 h1
      exact q2 n ⟨k1, by rw [k2]; exact h2, by rw [k3]; exact h3⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hok : Ok g := ⟨h1.tame, h1.full0, h1.cont, h1.zero⟩
    have hz : ∀ {t}, Gn g t = 0 ↔ t ∈ Zg g := Gn_zero hok h2
    refine ⟨h1, h2, fun n a b hn => ?_, fun u hu => ?_, fun n hn k => h5 n hn (hz.2 k)⟩
    · obtain ⟨k1, rfl, rfl⟩ := exc_iff.1 hn
      refine ⟨?_, fun u hu k => ?_, fun s hs t ht hst k => ?_⟩
      · by_contra k
        exact h3 n ⟨(0, 0), k1, Or.inl fun ⟨c1, c2, c3⟩ => k ⟨c1, hz.1 c2, hz.1 c3⟩⟩
      · exact h3 n ⟨(u, 0), k1, Or.inr (Or.inl ⟨hu.1, hu.2, hz.2 k⟩)⟩
      · exact h3 n ⟨(s, t), k1, Or.inr (Or.inr ⟨hs.1, hst, ht.2, by simp only [P106.En_eq hok]; exact k⟩)⟩
    · by_contra k
      refine h4 ⟨u, fun k' => hu (hz.1 k'), fun n ⟨c1, c2, c3⟩ => k ⟨n, _, _, exc_iff.2 ⟨c1, rfl, rfl⟩, c2, c3⟩⟩

theorem nullMeasurableSet_nice (μ : Measure Geometry) [SFinite μ] : NullMeasurableSet {g | Nice g} μ := by
  have e : {g | Nice g} = {g | Gen g} ∩ ({g | Continuous g.force} ∩ ((⋂ n, {g | ∃ q, (g, q) ∈ BadLoop n}ᶜ) ∩
      ({g | ∃ q, (g, q) ∈ BadCover}ᶜ ∩ ⋂ n : ℕ, {g | 0 < rationalTime n → Gn g (rationalTime n) ≠ 0}))) := by
    ext g
    simp only [mem_ofPred_eq, nice_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [e]
  refine (P106.nullMeasurableSet_gen μ).inter (P106.measurableSet_force.nullMeasurableSet.inter
    ((NullMeasurableSet.iInter fun n => (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (BadLoop_meas n)).compl).inter
      ((MoT.Pf.S18_N7m.nullMeasurableSet_proj μ BadCover_meas).compl.inter (NullMeasurableSet.iInter fun n => ?_))))
  by_cases hn : 0 < rationalTime n
  · simp only [hn, true_imp_iff]
    exact ((Gn_meas.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton (0 : ℝ))).compl.nullMeasurableSet
  · simp [hn]

/-- **Almost every branch is nice.** -/
theorem ae_nice (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ), Nice g := by
  have hgen := P106.ae_gen h hγ
  obtain ⟨hB, hpr, hm, hb, -⟩ := h.2.2 γ hγ
  have hP := hB.1
  obtain ⟨hκ1, hκ2⟩ := (show 8 / 3 < kappa γ ∧ kappa γ < 4 from
    ⟨hγ.2.1, by unfold kappa; nlinarith [hγ.1, hγ.2.2]⟩)
  have hκ : 0 < kappa γ := by linarith
  have hδ : 0 < 3 - 8 / kappa γ := by
    rw [sub_pos, div_lt_iff₀ hκ]; linarith
  have hS : SFinite fairSigns := inferInstance
  have h0 : ∀ᵐ b ∂branchSampleLaw (kappa γ), (b.1 0 = 0 ∧ ∀ t, 0 ≤ b.1 t) ∧ ∀ n : ℕ, 0 < rationalTime n → b.1 (rationalTime n) ≠ 0 := by
    have h1 : ∀ᵐ w ∂squaredBessel (3 - 8 / kappa γ), (w 0 = 0 ∧ ∀ t, 0 ≤ w t) ∧
        ∀ n : ℕ, 0 < rationalTime n → w (rationalTime n) ≠ 0 := by
      refine hB.2.1.and (ae_all_iff.2 fun n => ?_)
      by_cases hn : 0 < rationalTime n
      · filter_upwards [bessel_ne hδ hB hn] with w hw _ using hw
      · exact ae_of_all _ fun w k => absurd k hn
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hn := nullMeasurableSet_nice (branchLaw (kappa γ))
  rw [ae_iff]
  show branchLaw (kappa γ) {g | Nice g}ᶜ = 0
  have hn' : NullMeasurableSet {g | Nice g}ᶜ ((branchSampleLaw (kappa γ)).map (branchGeometry (kappa γ))) := hn.compl
  unfold branchLaw at hgen ⊢
  rw [Measure.map_apply₀ hm hn']
  refine ae_iff.1 ?_
  filter_upwards [hb, h0, ae_of_ae_map hm hgen] with b hb hb0 hg
  have hz := gap_zero hκ hb0.1.2
  have hu : ∀ u, 0 < b.1 u → excursionStart b.1 u < excursionEnd b.1 u := fun u hu => by
    obtain ⟨n, hn⟩ := (P105.interval_iff b _ _).2 ⟨u, hu, rfl, rfl⟩
    exact (hb.2.2.2.2 n _ _ hn).1.1
  refine ⟨hg, P106.force_cont hb0.1.2 hg.cont, fun n a c hn => ?_, fun u hu0 => ?_, fun n hn k => hb0.2 n hn ((hz _).1 k)⟩
  · obtain ⟨u, h1, rfl, rfl⟩ := (P105.interval_iff b _ _).1 ⟨n, hn⟩
    obtain ⟨-, -, e1, e2, e3⟩ := exc_spec hb0.1.1 h1 (hu u h1)
    refine ⟨⟨hu u h1, (hz _).2 e1, (hz _).2 e2⟩, fun s hs k => e3 s hs ((hz _).1 k), fun s hs t ht hst k => ?_⟩
    exact hst.ne ((hb.2.2.2.2 n _ _ hn).1.2.2 hs ht k)
  · have h1 : 0 < b.1 u := lt_of_le_of_ne (hb0.1.2 u) fun k => hu0 ((hz u).2 k.symm)
    obtain ⟨n, hn⟩ := (P105.interval_iff b _ _).2 ⟨u, h1, rfl, rfl⟩
    obtain ⟨e1, e2, -⟩ := exc_spec hb0.1.1 h1 (hu u h1)
    exact ⟨n, _, _, hn, e1, e2⟩

/-! ### Consequences -/

theorem Nice.thin' {g : Geometry} (h : Nice g) {s t : ℝ≥0} (hst : s < t) : ∃ u ∈ Ioo s t, u ∉ Zg g := by
  obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hst)
  exact ⟨_, hn, h.thin n (zero_le.trans_lt hn.1)⟩

theorem Nice.zero {g : Geometry} (h : Nice g) : (0 : ℝ≥0) ∈ Zg g := by
  by_contra k
  obtain ⟨n, a, b, -, h2, -⟩ := h.cover 0 k
  exact absurd h2 (not_lt.2 zero_le)

/-- The zeros are not bounded. -/
theorem Nice.late {g : Geometry} (h : Nice g) (t : ℝ≥0) : ∃ u ≥ t, u ∈ Zg g := by
  obtain ⟨u, hu, hu'⟩ := h.thin' (show t < t + 1 from lt_add_one t)
  obtain ⟨n, a, b, h1, h2, h3⟩ := h.cover u hu'
  exact ⟨b, hu.1.le.trans h3.le, (h.loop n a b h1).1.2.2⟩

theorem Nice.inj {g : Geometry} (h : Nice g) {s t : ℝ≥0} (hst : s < t) (hno : ∀ u ∈ Icc s t, u ∉ Zg g) :
    InjOn g.full (Icc s t) := by
  obtain ⟨n, a, b, h1, h2, h3⟩ := h.cover s (hno s ⟨le_rfl, hst.le⟩)
  obtain ⟨⟨-, -, l2⟩, -, l3⟩ := h.loop n a b h1
  have hb : t < b := not_le.1 fun k => hno b ⟨h3.le, k⟩ l2
  have hI : ∀ u ∈ Icc s t, u ∈ Ico a b := fun u hu => ⟨h2.le.trans hu.1, hu.2.trans_lt hb⟩
  intro u hu v hv e
  rcases lt_trichotomy u v with k | k | k
  · exact absurd e (l3 u (hI u hu) v (hI v hv) k)
  · exact k
  · exact absurd e.symm (l3 v (hI v hv) u (hI u hu) k)

end CriticalFK.P114
