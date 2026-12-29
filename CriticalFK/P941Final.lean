import CriticalFK.P941Limit
import CriticalFK.P616Plan

/-! P941: `P616.Gap8`. The weights `1{a ≤ rimArea ≤ b, N = m}` with generic levels see every loop; the limit of the disks is `P941Limit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- What holds for almost every surface holds for almost every cut. -/
theorem surface_ae {W : Window} {ρ : Sph} {M : Measure (Fld W)} {ν : Measure LoopCollection} {A : Set (LoopCollection × Loop)} {J : Measure (Rec W)}
    (H : CutLaw W ρ M ν A J) {P : Fld W × LoopCollection → Prop} (h : ∀ᵐ x ∂M.prod ν, P x) : ∀ᵐ r ∂J, P r.1.1 := by
  obtain ⟨Z, hZ, mZ, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mk := P793.measurable_base (W := W) H.count
  have mZ' : MeasurableSet (Prod.fst ⁻¹' Z : Set (Base W)) := measurable_fst mZ
  have h1 : ∀ᵐ b ∂J.map Prod.fst, b ∉ (Prod.fst ⁻¹' Z : Set (Base W)) := by
    rw [H.base, ← measure_eq_zero_iff_ae_notMem, Measure.bind_apply mZ' mk.aemeasurable]
    refine (lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => ?_)).trans lintegral_zero
    show ((counting A x.2).map (Prod.mk x)) _ = 0
    rw [Measure.map_apply measurable_prodMk_left mZ',
      show Prod.mk x ⁻¹' (Prod.fst ⁻¹' Z : Set (Base W)) = ∅ from eq_empty_of_forall_notMem fun _ h => hx h, measure_empty]
  exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun r hr => by_contra fun hn => hr (hZ hn)

theorem generic_of (hE : E1_twoEnded) {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hs : ∀ᵐ y ∂ballLaw, y.2.IsSimpleDisjoint)
    {N : Rim → ℝ≥0∞} {a c : ℝ} (hN : Reads a N) (hc : 0 < c) (h : ∀ᵐ r ∂J, rimArea r.rim ≠ ENNReal.ofReal c) : Generic c := by
  have := plane_sigma hE
  have h1 : ∀ᵐ x ∂twoEnded, mass 2 x ≠ ENNReal.ofReal c := by
    have h2 : ∀ᵐ v ∂twoEnded.map (fun h => (mass 2 h).toReal), v ∉ ({c} : Set ℝ) := by
      rw [hE.2.2.2.2.1]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)))
    refine (ae_of_ae_map hE.2.2.1 h2).mono fun x hx e => hx ?_
    show (mass 2 x).toReal = c
    rw [e, ENNReal.toReal_ofReal hc.le]
  have h3 : ∀ᵐ y ∂ballLaw, ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
      ∃ r : Rec deletedPlane, r.1 = (y, occurrenceLoop i) ∧ Valid pole r ∧ rimArea r.rim ≠ ENNReal.ofReal c := all_loops hJ (hJ.valid.and h)
  have h1' : ∀ᵐ y ∂ballLaw, mass 2 y.1 ≠ ENNReal.ofReal c := Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [h1', h3, hs] with y p q s
  refine ⟨p, fun L hL => ?_⟩
  obtain ⟨⟨i, rfl⟩, h0, -⟩ := hL
  obtain ⟨⟨b, q', O, I⟩, e, H, hr⟩ := q i h0
  obtain rfl : b = (y, occurrenceLoop i) := e
  have h4 := (hN deletedPlane pole (Or.inr ⟨rfl, rfl⟩) _ _ _ _ _ _ H s).1
  exact fun e' => hr (h4.trans e')

theorem big_finite {y : Ball} (Y : Fine y) {a : ℝ} (ha : 0 < a) {L : Loop} (h0 : S08.surroundsZero L) (hp : pole ∉ L.trace) : (Big a y.1 y.2 L).Finite := by
  obtain ⟨Λ, hΛ, h1⟩ := outer_loop Y ha
  obtain ⟨R, hR0, hR⟩ := trace_bdd (Lp.pole hΛ)
  refine (finite_between (isCompact_closedBall (0 : ℂ) R) Y.simple h0 hp).subset fun M hM => ⟨hM.1, ?_, hM.2.1⟩
  exact ((below_big Y hΛ hM.1 h1 hM.2.2).trans (P937.inner_disk hR0 hR)).trans (image_mono Metric.ball_subset_closedBall)

theorem ar_pos {y : Ball} (Y : Fine y) {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) : 0 < ar y.1 L := by
  rw [ar, P291.area_two]
  refine Y.good.2.1.2.2 _ (P613.outside_open hs hp) inter_subset_left ?_
  obtain ⟨R, hR0, hR⟩ := trace_bdd hp
  have hz : pt ((R + 1 : ℝ) : ℂ) ∉ S43.disk R := fun ⟨w, hw, e⟩ => by
    rw [show w = ((R + 1 : ℝ) : ℂ) from OnePoint.coe_injective e] at hw
    have := mem_ball_zero_iff.1 hw
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  refine ⟨((R + 1 : ℝ) : ℂ), ?_, ?_⟩
  · rw [P626.points_deleted]
    exact Complex.ofReal_ne_zero.2 (by linarith)
  · by_contra ho
    by_cases h4 : pt ((R + 1 : ℝ) : ℂ) ∈ L.trace
    · exact hz (hR h4)
    · exact hz (P937.inner_disk hR0 hR fun h => h.elim h4 ho)

/-- The probe 1. -/
def unitProbe : Probe where
  k := 0
  n := fun i => i.elim0
  pos := fun i => i.elim0
  φ := fun i => i.elim0
  f := fun i => i.elim0
  cont := fun i => i.elim0
  bd := fun i => i.elim0
  g := fun _ => 1
  gcont := continuous_const
  gbd := fun _ => ⟨zero_le_one, le_rfl⟩

theorem unitProbe_val (O : Rim) : unitProbe.val O = 1 := by
  have h : ∏ i, unitProbe.f i (O.2.1 (unitProbe.n i) (unitProbe.φ i)) = 1 := Fin.prod_univ_zero _
  rw [Probe.val, h, show unitProbe.g O.2.2 = 1 from rfl, mul_one, ENNReal.ofReal_one]

theorem refresh_le {G : Core → ℝ≥0∞} (h : ∀ I, G I ≤ 1) {I : Core} (hl : 0 < (perim 2 I.1).toReal) : refresh (fun I => gauge I.1 * G I) I ≤ gauge I.1 := by
  have := disk_sigma hl
  have mg : Measurable (gauge : PField → ℝ≥0∞) := (P601.measurable_mass.const_add 1).inv
  have h1 : ∫⁻ I', gauge I'.1 * G I' ∂coreLaw (perim 2 I.1).toReal ≤ gaugeMass (perim 2 I.1).toReal := by
    refine (lintegral_mono fun I' => (mul_le_mul_right (h I') _).trans (mul_one _).le).trans ?_
    have mm : Measurable fun y : PField × LoopCollection => gauge y.1 := mg.comp measurable_fst
    rw [coreLaw, lintegral_prod _ mm.aemeasurable, gaugeMass]
    exact lintegral_mono fun x => ((lintegral_const (gauge x)).trans (by rw [measure_univ, mul_one])).le
  rw [refresh, div_eq_mul_inv, mul_assoc]
  refine (mul_le_mul_right ((mul_le_mul_right h1 _).trans (ENNReal.inv_mul_le_one _)) _).trans (mul_one _).le

theorem perim_pos {W : Window} {ρ : Sph} {r : Rec W} (h : LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core) : 0 < (perim 2 r.core.1).toReal :=
  ENNReal.toReal_pos h.finite.1.1.ne' h.finite.1.2.1.ne

theorem Gap8_of (hp : S49.E1_polar) : CriticalFK.P616.Gap8 := by
  intro hC hR hN hH hU hE hd hc J hJ
  obtain ⟨mr, hN⟩ := hN
  have hN' : ∀ a : ℝ, 0 < a → ∃ N : Rim → ℝ≥0∞, Measurable N ∧ Reads a N := hN
  have := plane_sigma hE
  have sJ : SigmaFinite J := cut_sigma (M := twoEnded) (ν := S49.whole) hJ
  have kp : Kind deletedPlane pole := Or.inr ⟨rfl, rfl⟩
  have hF := fine_ae hC hE hp hd hc hU
  have hA : Set.Countable {t : ℝ≥0∞ | 0 < J {r | rimArea r.rim = t}} :=
    Measure.countable_meas_level_set_pos₀ (mr.comp_aemeasurable hJ.meas.2.2.1).nullMeasurable
  have hB : Set.Countable {c : ℝ | 0 < c ∧ 0 < J {r | rimArea r.rim = ENNReal.ofReal c}} := by
    refine MapsTo.countable_of_injOn (f := ENNReal.ofReal) (t := {t : ℝ≥0∞ | 0 < J {r | rimArea r.rim = t}}) (fun c hc => hc.2) ?_ hA
    intro c hc d hd e
    have := congrArg ENNReal.toReal e
    rwa [ENNReal.toReal_ofReal hc.1.le, ENNReal.toReal_ofReal hd.1.le] at this
  have hgen : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ c, x < c ∧ c < y ∧ Generic c := fun x y hx hxy => by
    obtain ⟨c, hc, h1, h2⟩ := (hB.dense_compl ℝ).exists_between hxy
    have hc0 : 0 < c := hx.trans_lt h1
    obtain ⟨N, -, rN⟩ := hN' 1 one_pos
    refine ⟨c, h1, h2, generic_of hE hJ (hU.mono fun _ h => h.2) rN hc0 ?_⟩
    have h3 : J {r | rimArea r.rim = ENNReal.ofReal c} = 0 := not_lt.1 (fun h => hc ⟨hc0, h⟩) |>.antisymm zero_le
    exact measure_eq_zero_iff_ae_notMem.1 h3
  choose a a0 a1 ga using fun k : ℕ => hgen 0 (1 / ((k : ℝ) + 1)) le_rfl (by positivity)
  choose b b0 b1 gb using fun k : ℕ => hgen k (k + 1) k.cast_nonneg (by linarith)
  choose N mN rN using fun k : ℕ => hN' (a k) (a0 k)
  let w : ℕ → Rim → ℝ≥0∞ := fun n => wt (N n.unpair.1) (a n.unpair.1) (b n.unpair.2.unpair.1) n.unpair.2.unpair.2
  refine ⟨w, fun n => wt_meas mr (mN _) _ _ _, ?_, fun n => ?_, fun n Φ G mG hG => ?_⟩
  · filter_upwards [hJ.valid, surface_ae hJ hF] with r H Y
    have hpL := P723.pole_of_sub H.sub
    have h1 := ar_pos Y H.simple hpL
    have h2 : ar r.1.1.1 r.1.2 < ⊤ := (measure_mono (subset_univ _)).trans_lt Y.fin
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos h1.ne' h2.ne)
    obtain ⟨k', hk'⟩ := exists_nat_ge (ar r.1.1.1 r.1.2).toReal
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (big_finite Y (a0 k) H.around hpL).encard_lt_top.ne
    refine ⟨Nat.pair k (Nat.pair k' m), ?_⟩
    have hs : Sel (a k) (b k') m r.1.1 r.1.2 :=
      ⟨ENNReal.ofReal_le_of_le_toReal ((a1 k).trans hk).le, (ENNReal.le_ofReal_iff_toReal_le h2.ne ((Nat.cast_nonneg _).trans (b0 k').le)).2
        (hk'.trans (b0 k').le), hm.symm⟩
    have h3 : w (Nat.pair k (Nat.pair k' m)) r.rim = 1 := by
      simp only [w, Nat.unpair_pair]
      rw [wt_eq kp (rN k) H Y.simple, if_pos hs]
    rw [h3]
    exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  · obtain ⟨T, -, e, hT⟩ := cut_sums (a := a n.unpair.1) (b := b n.unpair.2.unpair.1) (m := n.unpair.2.unpair.2) (Φ := unitProbe) kp hJ mr (mN n.unpair.1)
      gauge_meas fun I => le_rfl
    have h1 : ∫⁻ r, w n r.rim * gauge r.core.1 ∂J = ∫⁻ x, T x ∂ballLaw := by
      rw [ballLaw, ← e]
      exact lintegral_congr fun r => by rw [unitProbe_val, mul_one]
    rw [h1]
    refine (lintegral_mono_ae ?_).trans_lt (cap_fin hE (a0 n.unpair.1) ((Nat.cast_nonneg _).trans (b0 n.unpair.2.unpair.1).le))
    have hT' : ∀ᵐ y ∂ballLaw, Sums (W := deletedPlane) pole _ y (T y) := hT
    filter_upwards [hT', hF] with y ⟨v, hv, q⟩ Y
    rw [q]
    exact sum_le kp (rN _) Y.simple hv (fun I => le_rfl) Y.null
  · have m1 : Measurable fun I : Core => gauge I.1 * G I := gauge_meas.mul mG
    have h1 : ∀ I : Core, gauge I.1 * G I ≤ gauge I.1 := fun I => (mul_le_mul_right (hG I) _).trans (mul_one _).le
    obtain ⟨R, mR, hR'⟩ := refresh_meas m1
    have m2 : Measurable fun I : Core => min (R I) (gauge I.1) := mR.min gauge_meas
    have h2 : ∀ I : Core, min (R I) (gauge I.1) ≤ gauge I.1 := fun I => min_le_right _ _
    have e2 : ∀ I : Core, 0 < (perim 2 I.1).toReal → refresh (fun I => gauge I.1 * G I) I = min (R I) (gauge I.1) := fun I hI => by
      rw [hR' I hI, min_eq_left (refresh_le hG hI)]
    have he : ∀ l : ℝ, 0 < l → ∃ J', DiskCut l around J' ∧
        ∫⁻ r, w n r.rim * Φ.val r.rim * (gauge r.core.1 * G r.core) ∂J' = ∫⁻ r, w n r.rim * Φ.val r.rim * min (R r.core) (gauge r.core.1) ∂J' := fun l hl => by
      obtain ⟨J', hJ', hf⟩ := hd l hl
      refine ⟨J', hJ', (hf (fun O => w n O * Φ.val O) _ ((wt_meas mr (mN _) _ _ _).mul (val_meas Φ)) m1).trans ?_⟩
      exact lintegral_congr_ae (hJ'.valid.mono fun r H => by simp only; rw [e2 _ (perim_pos H)])
    have hb := (Nat.cast_nonneg _).trans (b0 n.unpair.2.unpair.1).le
    have x1 := limit_le (Φ := Φ) hC hR mr (mN _) (rN n.unpair.1) hH hU hE hp hd hc (a0 _) hb (ga _) (gb _) hJ m1 m2 h1 h2 he
    have x2 := limit_le (Φ := Φ) hC hR mr (mN _) (rN n.unpair.1) hH hU hE hp hd hc (a0 _) hb (ga _) (gb _) hJ m2 m1 h2 h1 fun l hl => by
      obtain ⟨J', q, e⟩ := he l hl
      exact ⟨J', q, e.symm⟩
    refine (x1.antisymm x2).trans ?_
    exact lintegral_congr_ae (hJ.valid.mono fun r H => by simp only; rw [e2 _ (perim_pos H)])

#print axioms Gap8_of
end CriticalFK.P941
