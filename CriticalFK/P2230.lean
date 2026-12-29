import CriticalFK.P1676Jump
import CriticalFK.P2185Plan

/-! P2230: `P2185.Gap2` (`NewLaw`): the landing of a jump is a new value of its side.
One symmetric Cauchy path: a fixed null set N contains no landing (`land_miss`: for one path and almost every factor c no landing is in N/c, as there are countably many landings, none of them 0; all factors are alike by the change of scale). The range of a path is a null set (`range_null`).
Past and future of a rational time q are independent, so no landing after q is in the range before q (`raw_one`). Then to the corner path (`corner_new`), the split and `limPath`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2230
open S08 S07 I01 P1645 P143 P1644 F04
open P1153 (tot)

variable {μ : Measure SP}

/-! ## One Cauchy path -/

/-- **A null set contains no landing.** -/
theorem land_miss (hμ : IsC μ) {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ w ∂μ, ∀ t, J w.val t → w.val t ∉ N := by
  have := hμ.prob
  obtain ⟨M, hNM, hM, hM0⟩ := exists_measurable_superset_of_null hN
  have hn : NullMeasurableSet {p : SP × ℝ | ∃ t : ℝ≥0, J p.1.val t ∧ p.2 * p.1.val t ∈ M} (μ.prod volume) := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) (μ.prod volume) (E := {q : (SP × ℝ) × ℝ≥0 | J q.1.1.val q.2 ∧ q.1.2 * q.1.1.val q.2 ∈ M})
    exact (meas_J measurable_fst.fst measurable_snd).inter ((measurable_fst.snd.mul (meas_val measurable_fst.fst measurable_snd)) hM)
  have h1 : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), p ∉ {p : SP × ℝ | ∃ t : ℝ≥0, J p.1.val t ∧ p.2 * p.1.val t ∈ M} := by
    refine ae_swap hn ?_
    filter_upwards [P1676.hit_none hμ (a := 0) (b := 1) (.inr one_ne_zero) 0] with w hw
    have h2 : ∀ᵐ c : ℝ, ∀ t ∈ {t | J w.val t}, c * w.val t ∉ M := by
      refine (ae_ball_iff (MoT.S32L4.countable_jumps w.property)).2 fun t ht => ?_
      have h0 : w.val t ≠ 0 := fun h => hw ⟨t, ht, by rw [h]; simp⟩
      refine measure_eq_zero_iff_ae_notMem.1 (?_ : volume ((fun c : ℝ => c * w.val t) ⁻¹' M) = 0)
      rw [Real.volume_preimage_mul_right h0, hM0, mul_zero]
    filter_upwards [h2] with c hc
    rintro ⟨t, h3, h4⟩
    exact hc t h3 h4
  rw [← Measure.prod_swap] at h1
  have h2 : ∀ᵐ c : ℝ, ∀ᵐ w ∂μ, ¬ ∃ t : ℝ≥0, J w.val t ∧ c * w.val t ∈ M := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h1)
  have h3 : ∃ᵐ c : ℝ, 0 < c := by
    rw [frequently_ae_iff]
    change volume (Ioi (0:ℝ)) ≠ 0
    simp
  obtain ⟨c, h4, h5⟩ := (h3.and_eventually h2).exists
  lift c to ℝ≥0 using h4.le
  have hc : 0 < c := by exact_mod_cast h4
  filter_upwards [(scale_preserving hμ c hc).quasiMeasurePreserving.ae h5] with w hw t ht hv
  have D := P1676.dil_scale c hc w
  have e : c * (t / c) = t := mul_div_cancel₀ _ hc.ne'
  refine hw ⟨t / c, fun h => ?_, hNM ?_⟩
  · rw [D.left, D.eq, e] at h
    exact ht (mul_left_cancel₀ D.pos.ne' h)
  · rw [D.eq, e, mul_inv_cancel_left₀ h4.ne']
    exact hv

/-- **The range of a path is a null set.** -/
theorem range_null (hμ : IsC μ) : ∀ᵐ w ∂μ, volume {h | ∃ u, Val w.val u h} = 0 := by
  have := hμ.prob
  have hn : NullMeasurableSet {p : ℝ × SP | ∃ u : ℝ≥0, Val p.2.val u p.1} ((volume : Measure ℝ).prod μ) := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ((volume : Measure ℝ).prod μ) (E := {q : (ℝ × SP) × ℝ≥0 | Val q.1.2.val q.2 q.1.1})
    exact meas_Val measurable_fst.snd measurable_snd measurable_fst.fst
  have h1 : ∀ᵐ p ∂(volume : Measure ℝ).prod μ, p ∉ {p : ℝ × SP | ∃ u : ℝ≥0, Val p.2.val u p.1} := by
    refine ae_swap hn ?_
    have h0 : ∀ᵐ h : ℝ, h ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with h hh
    exact (avoid_level hμ hh).mono fun w hw ⟨u, hu⟩ => hw u hu
  rw [← Measure.prod_swap] at h1
  exact (Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h1)).mono fun w hw => measure_eq_zero_iff_ae_notMem.2 hw

/-- **A landing is new, for one path.** -/
theorem raw_one (hμ : IsC μ) : ∀ᵐ w ∂μ, ∀ t u, u < t → J w.val t → ¬ Val w.val u (w.val t) := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have H : ∀ i (w : SP), Sh (d i) 0 w.val (stopS (d i) w).val := fun i w r hr => by rw [stopS_val, min_eq_left hr.le, zero_add]
  have H' : ∀ i (w : SP), Sh (d i) 0 (stopS (d i) w).val w.val := fun i w r hr => by rw [stopS_val, min_eq_left hr.le, zero_add]
  have h1 : ∀ᵐ w ∂μ, ∀ i : ℕ, (stopS (d i) w, shift (d i) w) ∉
      {x : SP × SP | ∃ y : ℝ≥0 × ℝ≥0, y.2 < d i ∧ J x.2.val y.1 ∧ Val x.1.val y.2 (x.1.val (d i) + x.2.val y.1)} := by
    refine ae_all_iff.2 fun i => split_ae hμ _ (fun ν _ => ?_) ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) ν
        (E := {x : (SP × SP) × (ℝ≥0 × ℝ≥0) | x.2.2 < d i ∧ J x.1.2.val x.2.1 ∧ Val x.1.1.val x.2.2 (x.1.1.val (d i) + x.1.2.val x.2.1)})
      exact (measurableSet_lt measurable_snd.snd measurable_const).inter ((meas_J measurable_fst.snd measurable_snd.fst).inter
        (meas_Val measurable_fst.fst measurable_snd.snd (((measurable_eval _).comp measurable_fst.fst).add (meas_val measurable_fst.snd measurable_snd.fst))))
    · filter_upwards [range_null hμ] with w hw
      have h2 : volume ((fun y => (stopS (d i) w).val (d i) + y) ⁻¹' {h | ∃ u, Val w.val u h}) = 0 := by
        rw [measure_preimage_add, hw]
      filter_upwards [land_miss hμ h2] with v hv
      rintro ⟨⟨t, u⟩, h3, h4, h5⟩
      refine hv t h4 ⟨u, ?_⟩
      have := (H' i w).val (stopS (d i) w).property h3 h5
      rwa [zero_add] at this
  filter_upwards [h1] with w hw t u hut hj hv
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hut)
  refine hw i ⟨(t - d i, u), hi.1, fun h => hj ?_, ?_⟩
  · change Function.leftLim (shift (d i) w).val (t - d i) = (shift (d i) w).val (t - d i) at h
    rw [P1676.shift_left hi.2, P1676.shift_at hi.2] at h
    linarith
  · have := (H i w).val w.property hi.1 hv
    rw [zero_add] at this
    change Val _ _ (w.val (min (d i) (d i)) + (shift (d i) w).val (t - d i))
    rwa [min_self, P1676.shift_at hi.2, add_sub_cancel]

/-! ## The corner path -/

theorem raw_new {P : Measure RawPath} (hP : IsRawCauchyLaw P) : ∀ᵐ w ∂P, ∀ t u i, u < t → J (two w i).val t → ¬ Val (two w i).val u ((two w i).val t) := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (raw_one hμ)),
    hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (raw_one hμ))] with w h1 h2 t u i
  fin_cases i
  · exact h1 t u
  · exact h2 t u

theorem corner_new {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, ∀ t u : ℝ≥0, u < t → (t : ℝ≥0∞) < v.1 → ∀ i, J (two v.2 i).val t → ¬ Val (two v.2 i).val u ((two v.2 i).val t) := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, -, -⟩ := hL z hz
  have h0 := raw_new hP
  have h1 : ∀ᵐ v ∂cornerLaw z, ∀ n : ℕ, (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ∃ y : ℝ≥0 × ℝ≥0, (y.2 < y.1 ∧ y.1 < TopologicalSpace.denseSeq ℝ≥0 n) ∧ ∃ i, J (two w i).val y.1 ∧ Val (two w i).val y.2 ((two w i).val y.1)} := by
    refine ae_all_iff.2 fun n => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) ν
        (E := {p : CadlagPath × (ℝ≥0 × ℝ≥0) | (p.2.2 < p.2.1 ∧ p.2.1 < TopologicalSpace.denseSeq ℝ≥0 n) ∧ ∃ i, J (two p.1 i).val p.2.1 ∧ Val (two p.1 i).val p.2.2 ((two p.1 i).val p.2.1)})
      refine ((measurableSet_lt measurable_snd.snd measurable_snd.fst).inter (measurableSet_lt measurable_snd.fst measurable_const)).inter ?_
      have hk : ∀ i, Measurable fun p : CadlagPath × (ℝ≥0 × ℝ≥0) => two p.1 i := fun i => (measurable_pi_apply i).comp (measurable_two.comp measurable_fst)
      change MeasurableSet {p : CadlagPath × (ℝ≥0 × ℝ≥0) | ∃ i, J (two p.1 i).val p.2.1 ∧ Val (two p.1 i).val p.2.2 ((two p.1 i).val p.2.1)}
      simp only [ofPred_exists]
      exact .iUnion fun i => (meas_J (hk i) measurable_snd.fst).inter (meas_Val (hk i) measurable_snd.snd (meas_val (hk i) measurable_snd.fst))
    · filter_upwards [h0] with w hw
      rintro ⟨y, ⟨h1, _⟩, i, h2, h3⟩
      exact hw y.1 y.2 i h1 h2 h3
    · rintro w w' c h ⟨y, ⟨h1, h2⟩, i, h3, h4⟩
      refine ⟨y, ⟨h1, h2⟩, i, (sh_two h i).jump (two w i).property h2 h3, ?_⟩
      rw [sh_two h i y.1 h2]
      exact (sh_two h i).val (two w i).property (h1.trans h2) h4
  filter_upwards [h1] with v hv t u hut ht i hj hi
  obtain ⟨n, h2, h3⟩ := exists_dn ht
  exact hv n h3 ⟨(t, u), ⟨hut, h2⟩, i, hj, hi⟩

/-! ## The split -/

theorem new_law : P2185.NewLaw := by
  intro L hL
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf := P2185.split_finite
  have key : ∀ᵐ v ∂uniformSplitLaw 1, ¬ ∃ q : ℝ≥0 × ℝ≥0, ∃ s, 0 < tot (P661.limPath v L) q.1 ∧ J (sideVal (P661.limPath v L) s) q.1 ∧ q.2 < q.1 ∧
      Val (sideVal (P661.limPath v L) s) q.2 (sideVal (P661.limPath v L) s q.1) := by
    refine ae_mix hk.aemeasurable (((P2185.new_null ((uniformSplitLaw 1).map fun v => P661.limPath v L)).preimage ⟨P1677.measurable_lim L, Measure.AbsolutelyContinuous.rfl⟩).compl) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
    filter_upwards [corner_new hz, (P149.L5_1_of.2 _ hz).2.1] with v h1 hr
    rintro ⟨⟨t, r⟩, s, h2, h3, h4, h5⟩
    rw [P1677.tot_limPath] at h2
    have h6 : ((P1677.fac L * t : ℝ≥0) : ℝ≥0∞) < v.1 := by
      by_contra hn
      rw [hr.2.2.2.2.2.1 _ (not_lt.1 hn)] at h2
      simp at h2
    have D : Dil L (P1677.fac L) (two v.2 (ix s)).val (sideVal (P661.limPath v L) s) :=
      ⟨hL, P1677.fac_pos hL, fun t => by cases s <;> rfl, (two v.2 (ix s)).property⟩
    have h7 := D.val h5
    rw [D.at] at h7
    exact h1 _ _ (mul_lt_mul_of_pos_left h4 (P1677.fac_pos hL)) h6 (ix s) (D.jump h3) h7
  filter_upwards [key] with v hv s τ u h1 h2 h3 h4
  exact hv ⟨(τ, u), s, h1, h2, h3, h4⟩

/-- **`P2185.Gap2`: a landing is new.** -/
theorem Gap2_of : CriticalFK.P2185.Gap2 := new_law

end CriticalFK.P2230
#print axioms CriticalFK.P2230.Gap2_of
