import CriticalFK.P580Behind

/-! P580: near a limit reading with an accessible helper which dips twice, every late base off the
exceptional rings has a regular buffered record of one type (pp. 184--187, 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 S20

variable {c : ScaleParameters} {buffers : S19.Buffers} {s : ℕ → LargeParameters} {interval : ℕ → ℕ}

/-- The exceptional rings of a type. -/
def HelperBad (c : ScaleParameters) (s : ℕ → LargeParameters) (e : PassageCase) (n : ℕ) :
    Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  if 0 < e.regime.D then BadRing c s (e.regime.D+2) (e.regime.D/42000) n else ∅

theorem helperBad_null (hs : AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (e : PassageCase) : Tendsto (fun n =>
      typicalLaw c (helperExperiment c buffers s interval) n (HelperBad c s e n)) atTop (𝓝 0) := by
  unfold HelperBad
  by_cases hD : 0 < e.regime.D
  · simp only [hD, ite_true]
    have hD' : (0:ℝ) < e.regime.D := by exact_mod_cast hD
    exact ring_null hs hf (by linarith) (by positivity)
  · simp only [hD, ite_false, measure_empty]; exact tendsto_const_nhds

section Continuity
variable {d : ℕ} (i : Fin 2) (b : Bool) (k : Fin (2*d))

theorem continuous_read : Continuous fun y : BaseReading d => (y.aperture i b).helper k :=
  (continuous_helper k).comp (continuous_aperture i b)
theorem cont_record : Continuous HelperReading.record :=
  continuous_fst.comp P574.helper_inducing.continuous
theorem cont_available : Continuous HelperReading.available :=
  (continuous_fst.comp continuous_snd).comp P574.helper_inducing.continuous
theorem cont_perimeter : Continuous HelperReading.perimeter :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp P574.helper_inducing.continuous
theorem cont_executed : Continuous HelperReading.executed :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).comp
    P574.helper_inducing.continuous
theorem cont_seed : Continuous HelperReading.seedDistance :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    continuous_snd))))).comp P574.helper_inducing.continuous
theorem cont_consumption : Continuous HelperReading.consumption :=
  (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd)))))).comp P574.helper_inducing.continuous

end Continuity

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem common_bound {m : ℕ} (κ : Fin m) {f : Fin m → ℝ≥0∞} (h : ∀ k < κ, f k ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < κ, ENNReal.ofReal δ < f k := by
  have h1 : ∀ k, ∃ δ : ℝ, 0 < δ ∧ (k < κ → ENNReal.ofReal δ < f k) := by
    intro k
    by_cases hk : k < κ
    · obtain ⟨r,-,h2,h3⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 (h k hk))
      exact ⟨r, ENNReal.ofReal_pos.1 h2, fun _ => h3⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose g hg0 hg using h1
  refine ⟨Finset.univ.inf' ⟨κ,Finset.mem_univ _⟩ g, (Finset.lt_inf'_iff _).2 fun k _ => hg0 k, fun k hk => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ k))).trans_lt (hg k hk)

/-- The accessible helper which dips twice, p. 196. -/
theorem helper_local (hbuf : buffers.Admissible) (hs : AdmissibleSequence c s) (a : Fin c.moment)
    {x : BaseReading c.moment} (h1 : ExactlyOnePositive x.main) (h2 : ⨆ K, (selected x).margin K = ∞)
    {κ : Fin (2*c.moment)} (h3 : ((selected x).helper κ).available = true)
    (h4 : ((selected x).helper κ).seedDistance = 0) (h5 : HelperTwoDips ((selected x).helper κ).record)
    (h6 : ((selected x).helper κ).perimeter = ∞) (h7 : ((selected x).helper κ).executed = ∞)
    (h8 : ∀ k < κ, ((selected x).helper k).consumption ≠ 0) :
    ∃ e, PassageCase.Valid e c.moment ∧ ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∀ z ∈ Late c buffers s interval n, z ∉ HelperBad c s e n → passageReading c (s n) z 0 a ∈ U →
        z ∈ Recorded c s a e n := by
  obtain ⟨D₀,hD₀,hD⟩ := half_ready (interval := interval) hbuf hs a h1 h2
  obtain ⟨D₁,hD₁,hH⟩ := near_shape h5.1 (dips := fun b => b.forward = true) (fun b hb => by
    have := h5.2 b.coordinate
    rwa [← hb] at this)
  obtain ⟨δ,hδ0,hδ⟩ := common_bound κ (f := fun k => ((selected x).helper k).consumption) h8
  obtain ⟨D,hD0,hDD⟩ := rat_below (lt_min (lt_min hD₀ (half_pos hD₁)) (lt_min (div_pos hδ0 three_pos) one_pos))
  obtain ⟨d1,d2⟩ := le_min_iff.1 hDD
  obtain ⟨d1,d3⟩ := le_min_iff.1 d1
  obtain ⟨d2,d4⟩ := le_min_iff.1 d2
  have hD' : (0:ℝ) < D := by exact_mod_cast hD0
  obtain ⟨j₀,hj⟩ := hD D hD0 d1
  obtain ⟨j₁,hj1⟩ := hH (2*D) (by linarith) (by linarith)
  set j := max (max j₀ j₁) 1 with hjd
  obtain ⟨M₀,hM⟩ := hj j ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨M₁,-,hM1⟩ := hj1 j ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M,hM0,hMM⟩ := rat_above (max M₀ (M₁+1))
  obtain ⟨m1,m2⟩ := max_le_iff.1 hMM
  have hkk : ∀ b : Bool, (if b then TransferKind.negative else .positive) ≠ .none ∧
      (if b then TransferKind.negative else .positive) ≠ .survivor := by intro b; cases b <;> simp
  let e : PassageCase := ⟨reg D j, M, if (positiveHalf x.main).forward then .negative else .positive,
    positiveHalf x.main, κ⟩
  have hev : PassageCase.Valid e c.moment := by
    refine ⟨reg_valid hD0 (le_max_right _ _), hM0, (hkk _).2, κ.isLt, ?_, ?_⟩
    · change (if (positiveHalf x.main).forward then TransferKind.negative else .positive) = _ ∨ _ → _
      cases hf : (positiveHalf x.main).forward <;> simp [e, hf]
    · change (if (positiveHalf x.main).forward then TransferKind.negative else .positive) = _ → _
      cases hf : (positiveHalf x.main).forward <;> simp
  obtain ⟨U,hU,hn⟩ := hM e rfl hM0 m1 rfl (hkk _).1
  obtain ⟨r₀,hr₀,hN⟩ := hM1 M₁ le_rfl
  have hc := fun k => continuous_read (d := c.moment) (positiveHalf x.main).coordinate
    (!(positiveHalf x.main).forward) k
  have e1 := ((cont_record.comp (hc κ)).continuousAt (x := x)).eventually hN
  have e2 := ((cont_available.comp (hc κ)).continuousAt (x := x)).preimage_mem_nhds
    (IsOpen.mem_nhds (isOpen_discrete {true}) h3)
  have e3 := ((cont_perimeter.comp (hc κ)).continuousAt (x := x)).eventually_const_lt
    (show ENNReal.ofReal (6*D+4*M+10) < _ from (ENNReal.ofReal_lt_top).trans_eq h6.symm)
  have e4 := ((cont_executed.comp (hc κ)).continuousAt (x := x)).eventually_const_lt
    (show ENNReal.ofReal (j+2) < _ from (ENNReal.ofReal_lt_top).trans_eq h7.symm)
  have e5 := ((cont_seed.comp (hc κ)).continuousAt (x := x)).eventually_lt_const
    (show _ < ENNReal.ofReal (D/42000) from h4.trans_lt (ENNReal.ofReal_pos.2 (by positivity)))
  have e6 : ∀ᶠ y in 𝓝 x, ∀ k < κ, ENNReal.ofReal (3*D) <
      ((y.aperture (positiveHalf x.main).coordinate (!(positiveHalf x.main).forward)).helper k).consumption := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k < κ
    · filter_upwards [((cont_consumption.comp (hc k)).continuousAt (x := x)).eventually_const_lt (hδ k hk)]
        with y hy _
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hy
    · exact Eventually.of_forall fun y h => absurd h hk
  refine ⟨e, hev, _, inter_mem hU (inter_mem e2 (e1.and (e3.and (e4.and (e5.and e6))))), ?_⟩
  filter_upwards [hn, placed (interval := interval) hbuf hs j le_rfl (max r₀ (10/D))] with n hn hp z hz hzb hzU
  obtain ⟨u1,u3,u2,u4,u5,u6,u7⟩ := hzU
  obtain ⟨hR,-⟩ := hn z hz u1
  obtain ⟨-,-,-,p1,p2⟩ := hp z hz a
  have hread : ∀ k : Fin (2*c.moment), ((passageReading c (s n) z 0 a).aperture (positiveHalf x.main).coordinate
      (!(positiveHalf x.main).forward)).helper k = helperReading z.1.1 z.1.2 (levelTime c (s n) z.2)
        (levelPerimeter c (s n) z.2) a (positiveHalf x.main).coordinate (!(positiveHalf x.main).forward) k := by
    intro k; rw [reading_main]; rfl
  have hP0 : 0 < levelPerimeter c (s n) z.2 := zero_lt_one.trans_le hR.place.unit
  have hb0 : 0 < e.regime.D := hD0
  unfold HelperBad at hzb
  rw [ite_eq_left hb0] at hzb
  simp only [Function.comp_apply, hread] at u2 u4 u5 u6 u7
  change (((passageReading c (s n) z 0 a).aperture _ _).helper κ).available = true at u3
  rw [hread] at u3
  refine helper_late (e := e) (D := D) (j := j) (M := M₁) rfl hD0 (by exact_mod_cast d4) hM0 rfl m2 hR hz.2.2.1 hzb
    ?_ (g := fun k => helperReading z.1.1 z.1.2 (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2) a
      (positiveHalf x.main).coordinate (!(positiveHalf x.main).forward) k) (fun _ => rfl) u3
    (fun X t h => u2 X t _ _ ((le_max_left _ _).trans p1) hP0 h) u4 u5 u6
    (fun k hk => u7 ⟨k,hk.trans κ.isLt⟩ hk)
  have := (le_max_right _ _).trans p2
  rwa [div_le_iff₀' hD'] at this

end CriticalFK.P580
