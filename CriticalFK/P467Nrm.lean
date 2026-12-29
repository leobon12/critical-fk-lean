import CriticalFK.P434Match
import CriticalFK.P285Bead
import CriticalFK.P282Median
import IGBlueprint.Lib.N29_2ChartPullback

/-! P467, part 3: the canonical chart of a surface, as a Borel function `nrm` of the field on an invariant Borel set `G0` of full measure, and of a
pair (surface, auxiliary field). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41

/-- The dilation of a surface and of an auxiliary field. -/
def dl (a : ℝ) (h : HField) : HField := chg 2 hWin (mulChart a) h
def dp (a : ℝ) (ψ : HField) : HField := pullAdd hWin (mulChart a) (fun _ => 0) ψ
def dd (a : ℝ) (x : HField × HField) : HField × HField := (dl a x.1, dp a x.2)

theorem lenM_two' (h : HField) (B : Set ℝ) : lenM 2 h B = P291.unit * P291.cr h B := by rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul]

theorem dil_of_nice {h : HField} (H : P291.Nice h) : P282.Dil 2 h := fun a ha => by
  ext B hB
  rw [Measure.map_apply (measurable_const_mul _) hB, ← measure_sdiff_null (P285.lenM_zero 2 _), ← measure_sdiff_null (s := _ ⁻¹' B) (P285.lenM_zero 2 h),
    lenM_two', lenM_two', (P291.cr_dil H.cg ha).2 _ (fun x hx => hx.2) (hB.diff (measurableSet_singleton 0))]
  congr 2
  ext x
  simp only [mem_image, Set.mem_sdiff, mem_singleton_iff, mem_preimage]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa [ha.ne'] using h1, mul_ne_zero ha.ne' h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a⁻¹ * x, ⟨h1, mul_ne_zero (inv_ne_zero ha.ne') h2⟩, mul_inv_cancel_left₀ ha.ne' x⟩

/-- Fine fields: diffuse full lengths, positive and finite. -/
def Fit (h : HField) : Prop := P291.Nice h ∧ P285.Good 2 h

theorem measurableSet_good : MeasurableSet {h : HField | P285.Good 2 h} := by
  have : {h : HField | P285.Good 2 h} = ⋂ s, {h | 0 < len 2 s h ∧ len 2 s h < ⊤} := by ext; simp [P285.Good]
  rw [this]
  exact MeasurableSet.iInter fun s => (measurableSet_lt measurable_const (P285.measurable_len 2 s)).inter
    (measurableSet_lt (P285.measurable_len 2 s) measurable_const)

theorem ae_good {W : ℝ → ℝ} (hW : BeadW W) : ∀ᵐ h ∂beadLaw 2 (W 2), P285.Good 2 h := by
  obtain ⟨-, -, -, -, hl, hF⟩ := P434.q3_lengths W hW 2 P291.near_two .left
  have mN : MeasurableSet {h | P285.Good 2 h}ᶜ := measurableSet_good.compl
  have key := hF ({h | P285.Good 2 h}ᶜ.indicator 1) (measurable_one.indicator mN)
  rw [lintegral_indicator_one mN] at key
  have h0 : ∫⁻ l in Ioi (0 : ℝ), ∫⁻ h, ({h | P285.Good 2 h}ᶜ.indicator 1 : HField → ℝ≥0∞) h ∂beadBy 2 (W 2) .left l = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun l hl' => ?_]
    · simp
    · show ∫⁻ h, ({h | P285.Good 2 h}ᶜ.indicator 1 : HField → ℝ≥0∞) h ∂beadBy 2 (W 2) .left l = 0
      rw [lintegral_indicator_one mN]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [(hl l hl').2.2.2] with h hh
      refine not_not.2 fun s => ?_
      cases s
      · rw [hh.1]; exact ⟨ENNReal.ofReal_pos.2 hl', ENNReal.ofReal_lt_top⟩
      · exact hh.2
  exact (measure_eq_zero_iff_ae_notMem.1 (key.trans h0)).mono fun h hh => not_not.1 hh

theorem dl_inv {a : ℝ} (ha : 0 < a) (h : HField) : dl a⁻¹ (dl a h) = h := P291.dil_inv ha h

theorem good_shift {h : HField} {c : ℝ} : P285.Good 2 (IGBlueprint.shift h c) ↔ P285.Good 2 h := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem exists_G : ∃ G : Set HField, P291.Inv G ∧ (∀ h ∈ G, Fit h) ∧ (∀ a : ℝ, 0 < a → ∀ h, dl a h ∈ G ↔ h ∈ G) ∧
    (∀ᵐ h ∂beadLaw 2 2, h ∈ G) ∧ ∀ᵐ h ∂beadLaw 2 3, h ∈ G := by
  obtain ⟨G, g, h2, h3⟩ := P434.exists_inv_both
  have k2 : ∀ᵐ h ∂beadLaw 2 2, P285.Good 2 h := ae_good (W := fun _ => 2) (Or.inl rfl)
  have k3 : ∀ᵐ h ∂beadLaw 2 3, P285.Good 2 h := by
    have := ae_good (W := beadWeight) (Or.inr rfl)
    rwa [show beadWeight 2 = 3 by norm_num [beadWeight]] at this
  have key : ∀ a : ℝ, 0 < a → ∀ h, dl a h ∈ G ∩ {h | P285.Good 2 h} ↔ h ∈ G ∩ {h | P285.Good 2 h} := fun a ha h => ?_
  · exact ⟨G ∩ {h | P285.Good 2 h}, ⟨g.meas.inter measurableSet_good, fun h hh => g.nice h hh.1, key, fun c h => and_congr (g.shift c h) good_shift⟩,
      fun h hh => ⟨g.nice h hh.1, hh.2⟩, key, h2.and k2, h3.and k3⟩
  have e : dl a h ∈ G ↔ h ∈ G := g.dil a ha h
  constructor
  · rintro ⟨h1, h4⟩
    have h5 := e.1 h1
    exact ⟨h5, fun s => by have := h4 s; rwa [show len 2 s (dl a h) = _ from P291.len_dil (g.nice h h5) s ha] at this⟩
  · rintro ⟨h1, h4⟩
    exact ⟨e.2 h1, fun s => by rw [show len 2 s (dl a h) = _ from P291.len_dil (g.nice h h1) s ha]; exact h4 s⟩

/-- **The good fields.** -/
def G0 : Set HField := exists_G.choose
theorem inv_G0 : P291.Inv G0 := exists_G.choose_spec.1
theorem meas_G0 : MeasurableSet G0 := inv_G0.meas
theorem fit {h : HField} (hh : h ∈ G0) : Fit h := exists_G.choose_spec.2.1 h hh
theorem dl_G0 {a : ℝ} (ha : 0 < a) {h : HField} : dl a h ∈ G0 ↔ h ∈ G0 := exists_G.choose_spec.2.2.1 a ha h
theorem ae_G2 : ∀ᵐ h ∂D2, h ∈ G0 := exists_G.choose_spec.2.2.2.1
theorem ae_G3 : ∀ᵐ h ∂D3, h ∈ G0 := exists_G.choose_spec.2.2.2.2

/-- The dilation to the canonical chart. -/
def md (h : HField) : ℝ := medianRadius 2 h

theorem md_pos {h : HField} (hh : h ∈ G0) : 0 < md h := P285.med_pos (fit hh).2
theorem md_dl {h : HField} (hh : h ∈ G0) {a : ℝ} (ha : 0 < a) : md (dl a h) = a⁻¹ * md h := P282.median_dil (dil_of_nice (fit hh).1) ha
theorem measurable_md : Measurable md := P285.measurable_med 2
theorem len_dl {h : HField} (hh : h ∈ G0) {a : ℝ} (ha : 0 < a) (s : Side) : len 2 s (dl a h) = len 2 s h := P291.len_dil (fit hh).1 s ha

theorem dl_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HField) : dl b (dl a h) = dl (a * b) h := by
  show chg 2 hWin _ (chg 2 hWin _ h) = _
  rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half hb), ← Complex.ofReal_mul]; rfl

theorem dp_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : HField) : dp b (dp a ψ) = dp (a * b) ψ := by
  have h1 := conf_mul_half ha
  have h2 := conf_mul_half hb
  show pullAdd hWin _ _ (pullAdd hWin _ _ ψ) = _
  rw [Lib.N4_6FieldCompose.pullAdd_comp h1.diff h1.inj h1.maps continuousOn_const h2.diff h2.inj h2.maps continuousOn_const]
  congr 1
  · funext z; simp [mulChart, mul_assoc]
  · funext z; simp

theorem dp_one (ψ : HField) : dp 1 ψ = ψ := by
  have : mulChart ((1 : ℝ) : ℂ) = fun z => z := funext fun z => by simp [mulChart]
  show pullAdd hWin _ _ ψ = ψ
  rw [this]; exact Lib.N27_1Q9.pull_id ψ

theorem dp_inv {a : ℝ} (ha : 0 < a) (ψ : HField) : dp a⁻¹ (dp a ψ) = ψ := by rw [dp_comp ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', dp_one]

theorem dd_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : HField × HField) : dd b (dd a x) = dd (a * b) x := Prod.ext (dl_comp ha hb _) (dp_comp ha hb _)
theorem dd_inv {a : ℝ} (ha : 0 < a) (x : HField × HField) : dd a⁻¹ (dd a x) = x := Prod.ext (dl_inv ha _) (dp_inv ha _)

/-- **The canonical chart.** -/
def nrm (h : HField) : HField := if h ∈ G0 then dl (md h) h else 0
/-- **The canonical chart of a pair.** -/
def nrmD (x : HField × HField) : HField × HField := if x.1 ∈ G0 then dd (md x.1) x else 0

theorem nrm_eq {h : HField} (hh : h ∈ G0) : nrm h = dl (md h) h := ite_eq_left hh
theorem nrmD_eq {x : HField × HField} (hh : x.1 ∈ G0) : nrmD x = dd (md x.1) x := ite_eq_left hh
theorem nrmD_fst (x : HField × HField) : (nrmD x).1 = nrm x.1 := by unfold nrmD nrm; split_ifs <;> rfl

theorem nrm_mem {h : HField} (hh : h ∈ G0) : nrm h ∈ G0 := by rw [nrm_eq hh]; exact (dl_G0 (md_pos hh)).2 hh
theorem md_nrm {h : HField} (hh : h ∈ G0) : md (nrm h) = 1 := by rw [nrm_eq hh, md_dl hh (md_pos hh), inv_mul_cancel₀ (md_pos hh).ne']
theorem len_nrm {h : HField} (hh : h ∈ G0) (s : Side) : len 2 s (nrm h) = len 2 s h := by rw [nrm_eq hh, len_dl hh (md_pos hh)]

/-- A dilation with median radius 1 is the canonical one. -/
theorem nrm_of_md {h : HField} (hh : h ∈ G0) (h1 : md h = 1) : nrm h = h := by rw [nrm_eq hh, h1]; exact P291.dil_one h
theorem nrmD_of_md {x : HField × HField} (hh : x.1 ∈ G0) (h1 : md x.1 = 1) : nrmD x = x := by
  rw [nrmD_eq hh, h1]; exact Prod.ext (P291.dil_one _) (dp_one _)

theorem nrm_dl {h : HField} {a : ℝ} (ha : 0 < a) : nrm (dl a h) = nrm h := by
  by_cases hh : h ∈ G0
  · rw [nrm_eq hh, nrm_eq ((dl_G0 ha).2 hh), md_dl hh ha, dl_comp ha (mul_pos (inv_pos.2 ha) (md_pos hh)), mul_inv_cancel_left₀ ha.ne']
  · rw [nrm, nrm, ite_eq_right hh, ite_eq_right fun h' => hh ((dl_G0 ha).1 h')]

theorem nrmD_dd {x : HField × HField} {a : ℝ} (ha : 0 < a) : nrmD (dd a x) = nrmD x := by
  by_cases hh : x.1 ∈ G0
  · have e : md (dd a x).1 = a⁻¹ * md x.1 := md_dl hh ha
    rw [nrmD_eq hh, nrmD_eq (x := dd a x) ((dl_G0 ha).2 hh), e, dd_comp ha (mul_pos (inv_pos.2 ha) (md_pos hh)), mul_inv_cancel_left₀ ha.ne']
  · have h2 : (dd a x).1 ∉ G0 := fun h' => hh ((dl_G0 ha).1 h')
    rw [nrmD, nrmD, ite_eq_right hh, ite_eq_right h2]

/-- A test which does not see dilations. -/
theorem inv_nrmD {F : HField × HField → ℝ≥0∞} (hF : ∀ x (a : ℝ), 0 < a → F (dd a x) = F x) {x : HField × HField} (hx : x.1 ∈ G0) : F (nrmD x) = F x := by
  rw [nrmD_eq hx, hF x _ (md_pos hx)]

/-! ## Measurability -/

theorem measurable_dl : Measurable fun q : HField × ℝ => dl (Real.exp q.2) q.1 := S13K.measurable_dil 2

theorem measurable_dp : Measurable fun q : HField × ℝ => dp (Real.exp q.2) q.1 :=
  Lib.N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := hWin) (V := hWin) (fun t : ℝ => mulChart (Real.exp t : ℝ)) (fun _ _ => 0)
    (fun t => (conf_mul_half (Real.exp_pos t)).diff) (fun t => (conf_mul_half (Real.exp_pos t)).inj) (fun t => (conf_mul_half (Real.exp_pos t)).maps)
    (fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z) (fun _ => continuousOn_const) fun _ _ => measurable_const

attribute [local irreducible] dl dp md G0 in
theorem measurable_nrm : Measurable nrm := by
  have h0 : Measurable fun h : HField => (h, Real.log (md h)) := measurable_id.prodMk (Real.measurable_log.comp measurable_md)
  have h1 : Measurable fun h : HField => dl (Real.exp (Real.log (md h))) h := measurable_dl.comp h0
  have e : nrm = fun h => if h ∈ G0 then dl (Real.exp (Real.log (md h))) h else 0 := by
    funext h; unfold nrm; split_ifs with hh
    · rw [Real.exp_log (md_pos hh)]
    · rfl
  rw [e]; exact Measurable.ite meas_G0 h1 measurable_const

attribute [local irreducible] dl dp md G0 in
theorem measurable_nrmD : Measurable nrmD := by
  have h0 : Measurable fun x : HField × HField => Real.log (md x.1) := Real.measurable_log.comp (measurable_md.comp measurable_fst)
  have h2 : Measurable fun x : HField × HField => (x.1, Real.log (md x.1)) := measurable_fst.prodMk h0
  have h3 : Measurable fun x : HField × HField => (x.2, Real.log (md x.1)) := measurable_snd.prodMk h0
  have h4 : Measurable fun x : HField × HField => dl (Real.exp (Real.log (md x.1))) x.1 := measurable_dl.comp h2
  have h5 : Measurable fun x : HField × HField => dp (Real.exp (Real.log (md x.1))) x.2 := measurable_dp.comp h3
  have h1 : Measurable fun x : HField × HField => dd (Real.exp (Real.log (md x.1))) x := h4.prodMk h5
  have e : nrmD = fun x => if x.1 ∈ G0 then dd (Real.exp (Real.log (md x.1))) x else 0 := by
    funext x; unfold nrmD; split_ifs with hh
    · rw [Real.exp_log (md_pos hh)]
    · rfl
  rw [e]; exact Measurable.ite (measurable_fst meas_G0) h1 measurable_const

/-- The canonical field as a function of the surface. -/
def nrmB : Bead 2 → HField := Quot.lift (fun p : Dec hWin 0 => nrm p.1) (by rintro p _ ⟨a, ha, rfl⟩; exact (nrm_dl ha).symm)
theorem nrmB_of (h : HField) : nrmB (Bead.of 2 h) = nrm h := rfl
theorem measurable_nrmB : Measurable nrmB := fun B hB =>
  (show MeasurableSet ((fun p : Dec hWin 0 => nrm p.1) ⁻¹' B) from (measurable_nrm.comp measurable_fst) hB)

end CriticalFK.P467
