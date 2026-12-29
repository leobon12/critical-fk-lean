import CriticalFK.P472Raw

/-! P472, part 17d: the identity of the length path with the raw splits is decided by Borel sets of samples, and holds for random splits. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen Vd ct)
open P114 (Same kf stq)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-- The state at almost every quantum time is a good surface. -/
def GoodT (d : MarkedD) (g : Geometry) : Prop :=
  ∀ᵐ t : ℝ, 0 < t → (t.toNNReal : ℝ≥0∞) < duration 2 d g → kf 2 (stateAt 2 d g (completeAt 2 d g t.toNNReal)) ∈ GS

theorem good_split (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (H : kf 2 (stateAt 2 d g s) ∈ GS) : Sp (Fs ((d, g), s)) = splitAt 2 d g s :=
  Sp_state hd hg (GS_surf H).good'

theorem Smp.not_bG (S : Smp h d g) (hQ : ∀ s, quantumClock 2 d g s = Qm ((d, g), s)) : GoodT d g ↔ (d, g) ∉ bG := by
  have hd := S.marks
  have hg := S.crit.gen
  unfold bG
  rw [mem_ofPred_eq, not_not, GoodT, ae_iff]
  refine iff_of_eq (congrArg (fun A => volume A = 0) ?_)
  ext t
  simp only [mem_ofPred_eq, E1, ← S.dur_eq hQ]
  constructor
  · intro h
    push Not at h
    refine ⟨h.1, h.2.1, fun k => h.2.2 ?_⟩
    rw [← S.comp_eq hQ h.2.1] at k
    exact (state_GS hd hg _).1 k
  · rintro ⟨h1, h2, h3⟩ k
    refine h3 ?_
    rw [← S.comp_eq hQ h2]
    exact (state_GS hd hg _).2 (k h1 h2)

/-- The path is not the constant zero. -/
theorem Smp.path_ne (S : Smp h d g) : ∃ t, (lengthReadout 2 d g).val t ≠ 0 := by
  have h0 : (pinchRun 2 d g).lengths.val 0 ∈ positiveSplits := S.corner.2.2.2.1 0 (by exact_mod_cast S.corner.1)
  refine ⟨0, fun k => ?_⟩
  change (lengthReadout 2 d g).val 0 ∈ positiveSplits at h0
  rw [k] at h0; exact lt_irrefl _ h0.1

/-- The Borel split is the length path, at almost every time after a given one. -/
theorem Smp.later_ae (S : Smp h d g) (hQ : ∀ s, quantumClock 2 d g s = Qm ((d, g), s)) (T : GoodT d g) (v : ℝ≥0) :
    ∀ᵐ t : ℝ, 0 < t → ((v + t.toNNReal : ℝ≥0) : ℝ≥0∞) < duration 2 d g → Rm ((d, g), v + t.toNNReal) = (lengthReadout 2 d g).val (v + t.toNNReal) := by
  have h1 : ∀ᵐ t : ℝ, 0 < t → (t.toNNReal : ℝ≥0∞) < duration 2 d g → Rm ((d, g), t.toNNReal) = (lengthReadout 2 d g).val t.toNNReal := by
    filter_upwards [T, path_ae S.path_ne] with t a b h0 h2
    rw [b h0]
    unfold P475.rawSplit Rm
    rw [ite_eq_left h2, ← S.comp_eq hQ h2]
    exact good_split S.marks S.crit.gen (a h0 h2)
  have h2 := (measurePreserving_add_left volume (v : ℝ)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with t a h0
  have e : ((v : ℝ) + t).toNNReal = v + t.toNNReal := by rw [Real.toNNReal_add v.coe_nonneg h0.le, Real.toNNReal_coe]
  have := a (add_pos_of_nonneg_of_pos v.coe_nonneg h0)
  rwa [e] at this

/-- **The identity at one time is decided by a Borel set.** -/
theorem Smp.not_bV (S : Smp h d g) (hQ : ∀ s, quantumClock 2 d g s = Qm ((d, g), s)) (T : GoodT d g) {o : Option ℕ} (ho : (d, g) ∈ Vo o)
    (hG : kf 2 (stateAt 2 d g (To o (d, g))) ∈ GS) :
    (lengthReadout 2 d g).val (quantumClock 2 d g (To o (d, g))).toNNReal = splitAt 2 d g (To o (d, g)) ↔ (d, g) ∉ bV o := by
  set s := To o (d, g) with hs
  set v := (quantumClock 2 d g s).toNNReal with hv
  have hσ := good_split S.marks S.crit.gen hG
  set σ := splitAt 2 d g s
  set z := (lengthReadout 2 d g).val with hz
  have hL := S.later_ae hQ T v
  have hdur : (v : ℝ≥0∞) < duration 2 d g := S.lt_dur s
  have hrc : Tendsto z (𝓝[≥] v) (𝓝 (z v)) := continuousWithinAt_Ioi_iff_Ici.1 ((lengthReadout 2 d g).2.isRightContinuous v)
  have near : ∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → dist (z (v + t.toNNReal)) (z v) < ε ∧
      ((v + t.toNNReal : ℝ≥0) : ℝ≥0∞) < duration 2 d g := fun {ε} hε => by
    have h1 : ∀ᶠ t in 𝓝[≥] v, dist (z t) (z v) < ε := hrc.eventually (Metric.ball_mem_nhds _ hε)
    have h2 : ∀ᶠ t : ℝ≥0 in 𝓝[≥] v, (t : ℝ≥0∞) < duration 2 d g :=
      ((ENNReal.continuous_coe.tendsto v).eventually (show ∀ᶠ t : ℝ≥0∞ in 𝓝 (v : ℝ≥0∞), t < duration 2 d g from gt_mem_nhds hdur)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨u, hu, hu2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show v < v + 1 by simp)).1 (h1.and h2)
    refine ⟨(u : ℝ) - v, sub_pos.2 (NNReal.coe_lt_coe.2 hu), fun t h0 ht => hu2 ⟨le_self_add, ?_⟩⟩
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ h0.le]; linarith
  have inE : ∀ (j : ℕ) (t : ℝ), ((d, g), t) ∈ E2 o j ↔ 1 / ((j : ℝ) + 1) < dist (Rm ((d, g), v + t.toNNReal)) σ := fun j t => by
    show 1 / ((j : ℝ) + 1) < dist (Rm ((d, g), (Qm ((d, g), To o (d, g))).toNNReal + t.toNNReal)) (Sp (Fs ((d, g), To o (d, g)))) ↔ _
    rw [← hs, ← hQ, ← hv, hσ]
  constructor
  · rintro e ⟨-, j, hj⟩
    obtain ⟨δ, h0, h1⟩ := near (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h0
    refine hj m (measure_mono_null (fun t ht => ?_) (ae_iff.1 hL))
    obtain ⟨a, -, b1, b2⟩ := ht
    intro k
    obtain ⟨c1, c2⟩ := h1 t b1 (b2.trans hm)
    rw [inE, k b1 c2, ← e] at a
    exact lt_asymm a c1
  · intro hn
    by_contra hne
    have hδ : 0 < dist (z v) σ := dist_pos.2 hne
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hδ)
    have h1 : ∃ m : ℕ, volume {t : ℝ | ((d, g), t) ∈ E2 o j ∩ (univ ×ˢ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)))} = 0 := by
      by_contra k
      push Not at k
      exact hn ⟨ho, j, k⟩
    obtain ⟨m, hm⟩ := h1
    obtain ⟨δ, h0, h2⟩ := near (half_pos hδ)
    set δ' := min δ (1 / ((m : ℝ) + 1)) with hδ'
    have hpos : 0 < δ' := lt_min h0 Nat.one_div_pos_of_nat
    obtain ⟨t, ht, a, b⟩ : ∃ t ∈ Ioo (0 : ℝ) δ', (0 < t → ((v + t.toNNReal : ℝ≥0) : ℝ≥0∞) < duration 2 d g → Rm ((d, g), v + t.toNNReal) = z (v + t.toNNReal)) ∧
        ((d, g), t) ∉ E2 o j ∩ (univ ×ˢ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1))) := by
      by_contra k
      push Not at k
      have h3 : volume (Ioo (0 : ℝ) δ') = 0 := by
        refine measure_mono_null (fun t ht => ?_) (measure_union_null (ae_iff.1 hL) hm)
        by_cases h4 : 0 < t → ((v + t.toNNReal : ℝ≥0) : ℝ≥0∞) < duration 2 d g → Rm ((d, g), v + t.toNNReal) = z (v + t.toNNReal)
        · exact Or.inr (k t ht h4)
        · exact Or.inl h4
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h3
      exact absurd h3 (not_le.2 hpos)
    obtain ⟨c1, c2⟩ := h2 t ht.1 (ht.2.trans_le (min_le_left _ _))
    have h5 : dist (Rm ((d, g), v + t.toNNReal)) σ ≤ 1 / ((j : ℝ) + 1) := not_lt.1 fun k =>
      b ⟨(inE j t).2 k, mem_univ _, ht.1, ht.2.trans_le (min_le_right _ _)⟩
    rw [a ht.1 c2] at h5
    have := dist_triangle_left (z v) σ (z (v + t.toNNReal))
    linarith

/-! ### The same geometry -/

theorem same_bG {g g' : Geometry} (e : Same g g') : (d, g) ∈ bG ↔ (d, g') ∈ bG := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

theorem same_bV {g g' : Geometry} (e : Same g g') (o : Option ℕ) : (d, g) ∈ bV o ↔ (d, g') ∈ bV o := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  cases o <;> rfl

theorem Smp.clock_eq (S : Smp h d g) (F : Fit0 d g) (s : ℝ≥0) : quantumClock 2 d g s = Qm ((d, g), s) :=
  P472.clock_eq S.marks S.crit.gen (fun _ _ hx => S.child F.child hx) s

/-- The identity at all indices. -/
theorem Smp.raw_iff (S : Smp h d g) (F : Fit0 d g) (T : GoodT d g) : Raw d g ↔ ∀ o, (d, g) ∉ bV o := by
  have hd := S.marks
  have hg := S.crit.gen
  have hQ := S.clock_eq F
  have z0 : (quantumClock 2 d g 0).toNNReal = 0 := by rw [P114.clock_zero, Real.toNNReal_zero]
  constructor
  · intro R o hb
    cases o with
    | none => exact (S.not_bV hQ T (o := none) hb.1 F.zero).1 (by show (lengthReadout 2 d g).val (quantumClock 2 d g 0).toNNReal = _; rw [z0]; exact R.zero) hb
    | some k =>
      obtain ⟨n, x, hx, ht, -⟩ := of_index 2 hd hg (show Vd k g from hb.1)
      have hG : kf 2 (stateAt 2 d g (To (some k) (d, g))) ∈ GS := by
        show kf 2 (stateAt 2 d g (ct (rationalPoint k) g)) ∈ GS
        rw [← ht]; exact F.state n x hx
      refine (S.not_bV hQ T (o := some k) hb.1 hG).1 ?_ hb
      show (lengthReadout 2 d g).val (quantumClock 2 d g (ct (rationalPoint k) g)).toNNReal = splitAt 2 d g (ct (rationalPoint k) g)
      rw [← ht]; exact R.cut n x hx
  · intro H
    refine ⟨?_, fun n x hx => ?_⟩
    · have := (S.not_bV hQ T (o := none) (mem_univ _) F.zero).2 (H none)
      change (lengthReadout 2 d g).val (quantumClock 2 d g 0).toNNReal = _ at this
      rw [z0] at this; exact this
    · obtain ⟨k, hv, ht, -⟩ := exists_index hd hg hx
      have hG : kf 2 (stateAt 2 d g (To (some k) (d, g))) ∈ GS := by
        show kf 2 (stateAt 2 d g (ct (rationalPoint k) g)) ∈ GS
        rw [ht]; exact F.state n x hx
      have := (S.not_bV hQ T (o := some k) hv hG).2 (H (some k))
      change (lengthReadout 2 d g).val (quantumClock 2 d g (ct (rationalPoint k) g)).toNNReal = splitAt 2 d g (ct (rationalPoint k) g) at this
      rwa [ht] at this

/-- What is known of the surfaces and of the length path of one sample. -/
structure Fit (d : S05.MarkedD) (g : Geometry) : Prop extends Fit0 d g where
  raw : Raw d g

theorem same_symm {g g' : Geometry} (e : Same g g') : Same g' g := ⟨e.full.symm, e.driver.symm, e.force.symm, e.exc.symm⟩

/-- **Good samples with good surfaces and raw splits**, for random splits. -/
theorem ae_fit (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Smp h p.1 g₀ ∧ Same p.2 g₀ ∧ Fit p.1 g₀ := by
  -- one split
  have one : ∀ z ∈ F04.positiveQuadrant, ∀ᵐ p ∂cutLaw z, p ∉ bG ∧ ∀ o, p ∉ bV o := fun z hz => by
    have hL := h8 z hz
    have hp := hL.1
    have hc := h6 _ (splitLaw_dirac hz)
    rw [cutMix_dirac] at hc
    have a0 := ae_fit0_one h1 h2 h3 h4 h5 h6 h7 h8 hz
    have a1 : ∀ᵐ t : ℝ, ∀ᵐ p ∂cutLaw z, (p, t) ∉ E1 := ae_of_all _ fun t => by
      have b := at_fixed (h7 z hz).1 hL.2.2.2.2 (hc.mono fun p k => ⟨k.2.2.1, k.1, k.2.2.2⟩) t.toNNReal
      filter_upwards [b, a0] with p b1 ⟨h, g₀, S, e, F, _⟩ hE
      have er : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run e
      have hQ := S.clock_eq F
      have hE' : ((p.1, g₀), t) ∈ E1 := by
        obtain ⟨p1, p2⟩ := p
        obtain ⟨a, b, c, e⟩ := e
        cases p2; cases g₀
        simp only at a b c e
        subst a b c e
        exact hE
      obtain ⟨c1, c2, c3⟩ := hE'
      rw [← S.dur_eq hQ] at c2
      rw [er] at b1
      obtain ⟨c, hc1, hc2, -⟩ := b1 c2
      have hrem : (cutReadout 2 (p.1, g₀)).exploration.remaining t.toNNReal = some (stateAt 2 p.1 g₀ (completeAt 2 p.1 g₀ t.toNNReal)) := by
        show (if (t.toNNReal : ℝ≥0∞) < duration 2 p.1 g₀ then _ else none) = _
        exact ite_eq_left c2
      rw [hrem] at hc1
      obtain rfl := Option.some.inj hc1
      refine c3 ?_
      show Fs ((p.1, g₀), Cm ((p.1, g₀), t.toNNReal)) ∈ GS
      rw [← S.comp_eq hQ c2]
      exact (state_GS S.marks S.crit.gen _).2 hc2.mem
    have a2 : ∀ᵐ p ∂cutLaw z, ∀ᵐ t : ℝ, (p, t) ∉ E1 :=
      (Measure.ae_ae_comm (p := fun p t => (p, t) ∉ E1) E1_meas.compl).2 a1
    filter_upwards [a0, a2] with p ⟨h, g₀, S, e, F, R⟩ b
    have b1 : p ∉ bG := by
      show ¬ (volume {t : ℝ | (p, t) ∈ E1} ≠ 0)
      rw [not_not]; simpa [ae_iff] using b
    have b2 := (S.not_bG (S.clock_eq F)).2 fun k => b1 ((same_bG (d := p.1) e).2 k)
    exact ⟨b1, fun o k => (S.raw_iff F b2).1 R o ((same_bV (d := p.1) e o).1 k)⟩
  have a1 : ∀ᵐ p ∂cutMix ρ, p ∉ bG := by
    rw [ae_iff]
    simpa using mix_null hρ bG_meas fun z hz => by
      have := ae_iff.1 ((one z hz).mono fun p k => k.1); simpa using this
  have a2 : ∀ᵐ p ∂cutMix ρ, ∀ o, p ∉ bV o := ae_all_iff.2 fun o => by
    rw [ae_iff]
    simpa using mix_null hρ (bV_meas o) fun z hz => by
      have := ae_iff.1 ((one z hz).mono fun p k => k.2 o); simpa using this
  filter_upwards [ae_fit0 h1 h2 h3 h4 h5 h6 h7 h8 hρ, a1, a2] with p ⟨h, g₀, S, e, F⟩ b1 b2
  have T := (S.not_bG (S.clock_eq F)).2 fun k => b1 ((same_bG (d := p.1) e).2 k)
  exact ⟨h, g₀, S, e, ⟨F, (S.raw_iff F T).2 fun o k => b2 o ((same_bV (d := p.1) e o).2 k)⟩⟩

end CriticalFK.P472
