import CriticalFK.P1627Window
import CriticalFK.P1627Swap
import MoT.AncBTest2

/-! P1627: the resampled field, and its scaling, read in the moving chart. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1627
open ST2 MoT

/-- The triple as marks on the sphere. -/
def mk (q : Tri) : Mk := ![pt q.1, pt q.2.1, pt q.2.2]

theorem mk_meas : Measurable mk :=
  Measurable.of_eval fun i => by
    fin_cases i
    · exact P49.measurable_pt.comp measurable_fst
    · exact P49.measurable_pt.comp measurable_snd.fst
    · exact P49.measurable_pt.comp measurable_snd.snd

theorem pt_inj' {y z : ℂ} (h : pt y = pt z) : y = z := OnePoint.coe_injective h

theorem mk_dis {q : Tri} (h : Dis q) : DistinctMarks (mk q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  · exact absurd (pt_inj' hij).symm h.1
  · exact absurd (pt_inj' hij) h.2.2
  · exact absurd (pt_inj' hij) h.1
  · exact absurd (pt_inj' hij) h.2.1
  · exact absurd (pt_inj' hij).symm h.2.2
  · exact absurd (pt_inj' hij).symm h.2.1

theorem norm_frac {q : Tri} (h : Dis q) (x : Sphere) : normalizingMap (mk q) x =
    fractional (q.2.2 * (q.2.1 - q.1)) (-(q.1 * (q.2.1 - q.2.2))) (q.2.1 - q.1) (-(q.2.1 - q.2.2)) x := by
  have h1 := sub_ne_zero.2 h.1
  have h2 := sub_ne_zero.2 h.2.1
  have h3 := sub_ne_zero.2 h.2.2.symm
  refine P48.normalizingMap_eq_fractional (mk_dis h) _ _ _ _ h.det (fun i => ?_) x
  fin_cases i
  · change (if (q.2.1 - q.1) * 0 + -(q.2.1 - q.2.2) = 0 then pole else pt ((q.2.2 * (q.2.1 - q.1) * 0 + -(q.1 * (q.2.1 - q.2.2))) /
      ((q.2.1 - q.1) * 0 + -(q.2.1 - q.2.2)))) = pt q.1
    rw [ite_eq_right (by rw [mul_zero, zero_add]; exact neg_ne_zero.2 h2)]
    congr 1
    rw [mul_zero, mul_zero, zero_add, zero_add, div_eq_iff (neg_ne_zero.2 h2)]; ring
  · change (if (q.2.1 - q.1) * 1 + -(q.2.1 - q.2.2) = 0 then pole else pt ((q.2.2 * (q.2.1 - q.1) * 1 + -(q.1 * (q.2.1 - q.2.2))) /
      ((q.2.1 - q.1) * 1 + -(q.2.1 - q.2.2)))) = pt q.2.1
    have h4 : (q.2.1 - q.1) * 1 + -(q.2.1 - q.2.2) = q.2.2 - q.1 := by ring
    rw [h4, ite_eq_right h3]
    congr 1
    rw [div_eq_iff h3]; ring
  · change (if q.2.1 - q.1 = 0 then pole else pt (q.2.2 * (q.2.1 - q.1) / (q.2.1 - q.1))) = pt q.2.2
    rw [ite_eq_right h1, mul_div_cancel_right₀ _ h1]

theorem norm_pt {q : Tri} (h : Dis q) {w : ℂ} (hw : den q w ≠ 0) : normalizingMap (mk q) (pt w) = pt (gch q w) := by
  rw [norm_frac h]
  change (if den q w = 0 then pole else pt (gch q w)) = _
  rw [ite_eq_right hw]

theorem symm_pt {q : Tri} (h : Dis q) {y : ℂ} (hy : y ≠ q.2.2) : (normalizingMap (mk q)).symm (pt y) = pt (cr q y) := by
  have h1 := sub_ne_zero.2 h.1
  have h2 := sub_ne_zero.2 h.2.1
  have h3 := sub_ne_zero.2 h.2.2.symm
  have h4 := sub_ne_zero.2 hy
  have e : den q (cr q y) = (q.2.1 - q.2.2) * (q.2.2 - q.1) / (y - q.2.2) := by
    rw [den, cr]; field_simp; ring
  have hd : den q (cr q y) ≠ 0 := by rw [e]; exact div_ne_zero (mul_ne_zero h2 h3) h4
  rw [Homeomorph.symm_apply_eq, norm_pt h hd]
  congr 1
  rw [gch_eq, eq_div_iff hd, e, cr]
  field_simp
  ring

theorem symm_pole {q : Tri} (h : Dis q) : (normalizingMap (mk q)).symm pole = pt (crI q 0) := by
  have h1 := sub_ne_zero.2 h.1
  rw [Homeomorph.symm_apply_eq, norm_frac h]
  have e : (q.2.1 - q.1) * crI q 0 + -(q.2.1 - q.2.2) = 0 := by
    rw [crI]; field_simp; ring
  exact (ite_eq_left e).symm

theorem symm_marks {s : State} {r : ℝ} {q : Tri} (h : Function.Injective (S02.trackedPoint (mk q)))
    (hb : ∀ i, (exch (s, mk q)).2 i ∈ (pt '' Metric.ball 0 r : Set Sphere)) : Good r q := by
  have t0 : S02.trackedPoint (mk q) 0 = pt 0 := rfl
  have t1 : S02.trackedPoint (mk q) 1 = pt 1 := rfl
  have t3 : S02.trackedPoint (mk q) 3 = pt q.1 := rfl
  have t4 : S02.trackedPoint (mk q) 4 = pt q.2.1 := rfl
  have t5 : S02.trackedPoint (mk q) 5 = pt q.2.2 := rfl
  have ne : ∀ (i j : Fin (3 + 3)) (y z : ℂ), i ≠ j → S02.trackedPoint (mk q) i = pt y → S02.trackedPoint (mk q) j = pt z → y ≠ z :=
    fun i j y z hij h1 h2 he => hij (h (by rw [h1, h2, he]))
  have hD : Dis q := ⟨ne 4 3 _ _ (by decide) t4 t3, ne 4 5 _ _ (by decide) t4 t5, ne 3 5 _ _ (by decide) t3 t5⟩
  have n0 : ∀ y ∈ ({0, 1} : Set ℂ), q.1 ≠ y ∧ q.2.1 ≠ y ∧ q.2.2 ≠ y := by
    rintro y (rfl | rfl)
    · exact ⟨ne 3 0 _ _ (by decide) t3 t0, ne 4 0 _ _ (by decide) t4 t0, ne 5 0 _ _ (by decide) t5 t0⟩
    · exact ⟨ne 3 1 _ _ (by decide) t3 t1, ne 4 1 _ _ (by decide) t4 t1, ne 5 1 _ _ (by decide) t5 t1⟩
  have un : ∀ z : ℂ, pt z ∈ (pt '' Metric.ball 0 r : Set Sphere) → ‖z‖ < r := by
    rintro z ⟨y, hy, he⟩
    rw [← pt_inj' he]; exact mem_ball_zero_iff.1 hy
  refine ⟨hD, n0, ?_, un _ ?_⟩
  · rintro y (rfl | rfl)
    · refine un _ ?_
      rw [← symm_pt hD (n0 0 (by simp)).2.2.symm]; exact hb 0
    · refine un _ ?_
      rw [← symm_pt hD (n0 1 (by simp)).2.2.symm]; exact hb 1
  · rw [← symm_pole hD]; exact hb 2

/-- The scaled field, with the term for the derivative. -/
def sc (a : ℂ) (k : PlaneField) : PlaneField := chg 2 ⊤ (fun w => a * w) k

theorem conf_sc {a : ℂ} (ha : a ≠ 0) : Conf (fun w : ℂ => a * w) ⊤ ⊤ :=
  ⟨by fun_prop, (mul_right_injective₀ ha).injOn, fun _ _ => trivial⟩

theorem sc_eq {a : ℂ} (ha : a ≠ 0) (k : PlaneField) :
    sc a k = shift (S03F1.comp ⊤ (fun w => a * w) k) (2 * Real.log ‖a‖) := by
  rw [sc, S03S2.chg_eq 2 (conf_sc ha)]
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have : corr 2 (fun w : ℂ => a * w) = fun _ => 2 * Real.log ‖a‖ := by
    funext z
    rw [corr, hq, deriv_const_mul_field, deriv_id'', mul_one]
  rw [this]; rfl

theorem sc_meas {a : ℂ} (ha : a ≠ 0) : Measurable (sc a) := by
  have h : sc a = fun k => shift (S03F1.comp ⊤ (fun w => a * w) k) (2 * Real.log ‖a‖) := funext (sc_eq ha)
  rw [h]
  exact Lib.N25_2.measurable_shiftMap.comp ((S03F1.measurable_comp (conf_sc ha)).prodMk measurable_const)

variable {Ω V : Window} {s : State} {c : ℝ}

theorem res_read (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) {ψ : ℂ → ℂ} (hψ : Conf ψ Ω V) (he : ∀ z ∈ points Ω, f (pt z) = pt (ψ z)) (H : HMinusOne) :
    restrictField Ω (shift (localField 2 (recoordinate 2 H f)) c) = chg 2 Ω ψ (restrictField V (shift (localField 2 H) c)) := by
  rw [P02.restrictField_shift_general le_top, P02.restrictField_shift_general le_top, P46.recoordinate_chg H f hf hψ he,
    Anc8.chg_shift hψ]

theorem res_field {q : Tri} (hq : Dis q) (h0 : ∀ w ∈ points Ω, den q w ≠ 0) (hm : MapsTo (gch q) (points Ω) (points V)) :
    restrictField Ω (fld (resampledState s (mk q), c)) = chg 2 Ω (gch q) (restrictField V (fld (s, c))) :=
  res_read _ (normalizingMap_spec (mk_dis hq)).1 (gch_conf hq h0 hm) (fun z hz => norm_pt hq (h0 z hz)) s.1

theorem res_scaled {a : ℂ} (ha : a ≠ 0) {p : Tri} (hp : Dis p) (hd : den p a ≠ 0) (h0 : ∀ w ∈ points Ω, den (mv a p) w ≠ 0)
    (hm : MapsTo (gch (mv a p)) (points Ω) (points V)) :
    restrictField Ω (sc a (fld (resampledState s (mk p), c))) = chg 2 Ω (gch (mv a p)) (restrictField V (fld (s, c))) := by
  have hdet : a * 1 - 0 * 0 ≠ 0 := by simpa using ha
  obtain ⟨A, hA⟩ := P10.exists_frac a 0 0 1 hdet
  have hAm : IsMobius A := ⟨a, 0, 0, 1, hdet, hA⟩
  have hN := (normalizingMap_spec (mk_dis hp)).1
  have hAp : ∀ z : ℂ, A (pt z) = pt (a * z) := fun z => by rw [hA, P10.frac_pt]; simp
  have e1 : sc a (fld (resampledState s (mk p), c)) =
      shift (localField 2 (recoordinate 2 (recoordinate 2 s.1 (normalizingMap (mk p))) A)) c := by
    have := res_read (Ω := ⊤) (V := ⊤) (c := c) A hAm (conf_sc ha) (fun z _ => hAp z) (recoordinate 2 s.1 (normalizingMap (mk p)))
    rw [P11.restrict_top, P11.restrict_top] at this
    exact this.symm
  rw [e1, P46.recoordinate_comp _ _ _ hN hAm]
  refine res_read _ (P46.isMobius_trans _ _ hN hAm) (gch_conf (mv_dis ha hp hd) h0 hm) (fun z hz => ?_) s.1
  obtain ⟨x0, x, x2⟩ := p
  have := gch_scale (a := a) (x := x) hp.2.2 hd z
  rw [Homeomorph.trans_apply, hAp, norm_pt hp (this.2 (h0 z hz))]
  exact congrArg pt this.1.symm

end CriticalFK.P1627
#print axioms CriticalFK.P1627.symm_marks
#print axioms CriticalFK.P1627.res_field
#print axioms CriticalFK.P1627.res_scaled
#print axioms CriticalFK.P1627.sc_meas
