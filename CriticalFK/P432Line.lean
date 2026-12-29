import CriticalFK.P432Bead
import CriticalFK.P432Ae
import CriticalFK.P432One
import CriticalFK.P432Dil
import MoT.S34J1C

/-! P432: almost every bead of weight 3 has a good length on the whole line, also at its mark 0. So it stays good when the opening mark
is moved, and in the chart of a third mark. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P432
open S41 P291

/-- The critical length on the whole line. -/
abbrev cl (h : HField) : Measure ℝ := S04.boundaryCritical hWin univ h

/-- A field with a good length on the whole line. -/
structure Fl (h : HField) : Prop where
  cg : CG univ h
  atom : ∀ x, cl h {x} = 0
  full : ∀ O : Set ℝ, IsOpen O → O.Nonempty → 0 < cl h O

theorem flat_all : FlatEdge hWin univ := ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

variable {h : HField} {ψ : ℂ → ℂ} {g : ℝ → ℝ} {I : Set ℝ}

theorem fl_chart (H : Fl h) (hψ : EdgeChart ψ hWin hWin I univ g) (hg : ∀ O, IsOpen O → O ⊆ I → IsOpen (g '' O)) :
    CG I (chg 2 hWin ψ h) ∧ (∀ x, S04.boundaryCritical hWin I (chg 2 hWin ψ h) {x} = 0) ∧
      ∀ O, IsOpen O → O.Nonempty → O ⊆ I → 0 < S04.boundaryCritical hWin I (chg 2 hWin ψ h) O := by
  obtain ⟨h1, h2⟩ := cg_chart flat_all H.cg hψ
  refine ⟨h1, fun x => ?_, fun O hO hn hI => ?_⟩
  · by_cases hx : x ∈ I
    · rw [h2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.atom _
    · exact measure_mono_null (singleton_subset_iff.2 hx) (P88.critical_fin (U := hWin) I (chg 2 hWin ψ h)).1
  · rw [h2 _ hI hO.measurableSet]
    exact H.full _ (hg O hO hI) (hn.image _)

/-- The chart `a z + t`. -/
def af (a t : ℝ) (z : ℂ) : ℂ := (a : ℂ) * z + (t : ℂ)

theorem af_edge {a : ℝ} (ha : 0 < a) (t : ℝ) {I J : Set ℝ} (hI : IsOpen I) (h : ∀ x ∈ I, a * x + t ∈ J) :
    EdgeChart (af a t) hWin hWin I J (fun x => a * x + t) := by
  refine ⟨S34J1.conf_aff t ha, ⟨hI, fun x hx => ?_⟩, fun x hx => ⟨h x hx, ?_⟩⟩
  · obtain ⟨r, hr, h2⟩ := flat_all.2 x (mem_univ _)
    exact ⟨r, hr, h2⟩
  · have h1 : ContinuousAt (af a t) (x : ℂ) := by unfold af; fun_prop
    have h2 : af a t x = ((a * x + t : ℝ) : ℂ) := by unfold af; push_cast; rfl
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds

theorem af_open {a : ℝ} (ha : 0 < a) (t : ℝ) (O : Set ℝ) (hO : IsOpen O) : IsOpen ((fun x : ℝ => a * x + t) '' O) := by
  have : (fun x : ℝ => a * x + t) '' O = (Homeomorph.addRight t) '' ((Homeomorph.mulLeft₀ a ha.ne') '' O) := by
    rw [image_image]; rfl
  rw [this]
  exact (Homeomorph.addRight t).isOpenMap _ ((Homeomorph.mulLeft₀ a ha.ne').isOpenMap O hO)

theorem Fl.aff (H : Fl h) {a : ℝ} (ha : 0 < a) (t : ℝ) : Fl (chg 2 hWin (af a t) h) := by
  obtain ⟨h1, h2, h3⟩ := fl_chart H (af_edge ha t isOpen_univ fun _ _ => mem_univ _) fun O hO _ => af_open ha t O hO
  exact ⟨h1, h2, fun O hO hn => h3 O hO hn (subset_univ _)⟩

theorem af_mul (a : ℝ) : af a 0 = mulChart (a : ℂ) := funext fun z => by simp [af, mulChart]
theorem af_add (t : ℝ) : af 1 t = fun z : ℂ => z + (t : ℂ) := funext fun z => by simp [af]

theorem fl_dil {a : ℝ} (ha : 0 < a) : Fl (chg 2 hWin (mulChart a) h) ↔ Fl h := by
  have k : ∀ {h : HField} {a : ℝ}, 0 < a → Fl h → Fl (chg 2 hWin (mulChart a) h) := fun {h a} ha H => by
    have := H.aff ha 0; rwa [af_mul] at this
  refine ⟨fun H => ?_, k ha⟩
  have := k (inv_pos.2 ha) H
  rwa [dil_inv ha] at this

theorem Fl.shift (H : Fl h) (c : ℝ) : Fl (IGBlueprint.shift h c) := by
  obtain ⟨h1, h2⟩ := cg_add flat_all H.cg (w := fun _ => c) continuousOn_const
  have h2 : cl (IGBlueprint.shift h c) = (cl h).withDensity fun _ => ENNReal.ofReal (Real.exp c) := h2
  rw [withDensity_const] at h2
  refine ⟨h1, fun x => ?_, fun O hO hn => ?_⟩
  · rw [h2, Measure.smul_apply, H.atom, smul_zero]
  · rw [h2, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (H.full O hO hn).ne'

theorem fl_shift {c : ℝ} : Fl (IGBlueprint.shift h c) ↔ Fl h := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem Fl.nice (H : Fl h) : Nice h := by
  obtain ⟨h1, h2, h3⟩ := fl_chart (I := {0}ᶜ) (ψ := af 1 0) (g := fun x => 1 * x + 0) H
    (af_edge one_pos 0 isOpen_compl_singleton fun _ _ => mem_univ _) fun O hO _ => af_open one_pos 0 O hO
  rw [af_mul, dil_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem Fl.move (H : Fl h) (t : ℝ) : Fl (chg 2 hWin (fun z => z + (t : ℂ)) h) := by
  rw [← af_add]; exact H.aff one_pos t

theorem view_edge {y : ℝ} (hy : y < 0) : EdgeChart (fun z => (y : ℂ) * (1 + z⁻¹)) hWin hWin {0}ᶜ univ (fun x => y * (1 + x⁻¹)) := by
  refine ⟨conf_view hy, flat, fun x hx => ⟨mem_univ _, ?_⟩⟩
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have h1 : ContinuousAt (fun z : ℂ => (y : ℂ) * (1 + z⁻¹)) (x : ℂ) := continuousAt_const.mul (continuousAt_const.add (continuousAt_inv₀ hx0))
  have h2 : (y : ℂ) * (1 + (x : ℂ)⁻¹) = ((y * (1 + x⁻¹) : ℝ) : ℂ) := by push_cast; rfl
  rw [← h2]
  exact h1.tendsto.mono_left nhdsWithin_le_nhds

/-- The chart of a third mark. -/
theorem Fl.view (H : Fl h) {y : ℝ} (hy : y < 0) : Nice (chg 2 hWin (fun z => (y : ℂ) * (1 + z⁻¹)) h) := by
  obtain ⟨h1, h2, h3⟩ := fl_chart H (view_edge hy) fun O hO hI => by
    have e : (fun x : ℝ => y * (1 + x⁻¹)) '' O = {y}ᶜ ∩ (fun t : ℝ => (t / y - 1)⁻¹) ⁻¹' O := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 : x ≠ 0 := hI hx
        have k : y * (1 + x⁻¹) / y - 1 = x⁻¹ := by field_simp [hy.ne]; ring
        refine ⟨fun h0 => ?_, ?_⟩
        · have h0 : y * (1 + x⁻¹) = y := h0
          have := inv_ne_zero hx0
          rw [h0, div_self hy.ne, sub_self] at k
          exact this k.symm
        · show (y * (1 + x⁻¹) / y - 1)⁻¹ ∈ O
          rw [k, inv_inv]; exact hx
      · rintro ⟨h0, hx⟩
        refine ⟨_, hx, ?_⟩
        show y * (1 + (t / y - 1)⁻¹⁻¹) = t
        rw [inv_inv]; field_simp [hy.ne]; ring
    rw [e]
    refine ContinuousOn.isOpen_inter_preimage (fun t ht => ?_) isOpen_compl_singleton hO
    have h0 : t / y - 1 ≠ 0 := fun h => ht (by
      have : t / y = 1 := by linarith
      rw [div_eq_one_iff_eq hy.ne] at this; exact this)
    have h1 : ContinuousAt (fun t : ℝ => t / y - 1) t := by fun_prop
    exact (h1.inv₀ h0).continuousWithinAt
  exact ⟨h1, h2, h3⟩

/-! ## The bead of weight 2 near its mark -/

theorem start_ae {A : Set HField} (mA : MeasurableSet A) (h2 : ∀ᵐ h ∂D2, h ∈ A) (hd : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart (a : ℂ)) h ∈ A ↔ h ∈ A) :
    ∀ᵐ p ∂Nk, moveStart 2 .left p.2 p.1 ∈ A := by
  have mg : Measurable (Aᶜ.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator mA.compl
  obtain ⟨φ, mφ, hφ⟩ := P430.exists_onBead mg fun s hs h => by
    show Aᶜ.indicator (1 : HField → ℝ≥0∞) (chg 2 hWin (mulChart (s : ℂ)) h) = _
    by_cases hh : h ∈ A
    · rw [indicator_of_notMem (show chg 2 hWin (mulChart (s : ℂ)) h ∉ Aᶜ from fun k => k ((hd s hs h).2 hh)),
        indicator_of_notMem (show h ∉ Aᶜ from fun k => k hh)]
    · rw [indicator_of_mem (show chg 2 hWin (mulChart (s : ℂ)) h ∈ Aᶜ from fun k => hh ((hd s hs h).1 k)), indicator_of_mem (show h ∈ Aᶜ from hh)]; rfl
  have h := (P430.Q7_marks_of.2.2 (fun q => φ q.1) (mφ.comp measurable_fst)).2
  simp only [hφ] at h
  have h0 : ∫⁻ h, (∫⁻ b in Ioo 0 (sideLens 2 h).2, Aᶜ.indicator (1 : HField → ℝ≥0∞) h) ∂D2 = 0 := by
    refine (lintegral_congr_ae (h2.mono fun h hh => ?_)).trans lintegral_zero
    simp [indicator_of_notMem (show h ∉ Aᶜ from fun k => k hh)]
  have h3 : ∫⁻ p, Aᶜ.indicator (1 : HField → ℝ≥0∞) (moveStart 2 .left p.2 p.1) ∂Nk = 0 := h.trans h0
  have m := mg.comp (P430.measurable_moveStart .left)
  filter_upwards [(lintegral_eq_zero_iff m).1 h3] with p hp
  by_contra hn
  exact one_ne_zero ((indicator_of_mem (show moveStart 2 .left p.2 p.1 ∈ Aᶜ from hn) (1 : HField → ℝ≥0∞)).symm.trans hp)

/-- A field which is good away from a point `y ≠ 0`. -/
def Off (h : HField) : Prop := ∃ y : ℝ, y ≠ 0 ∧ CG {y}ᶜ h

theorem two_off : ∀ᵐ h ∂D2, Off h := by
  obtain ⟨G, hG, h2⟩ := exists_set
  have h1 := start_ae hG.inv.meas h2 hG.inv.dil
  unfold Nk at h1
  have ms : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1} := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_rl .left).comp measurable_fst))
  rw [ae_restrict_iff' ms] at h1
  filter_upwards [h2, Measure.ae_ae_of_ae_prod h1] with h hh k
  have hR : 0 < rl .left h := ENNReal.toReal_pos (P291.len_pos (hG.inv.nice h hh) .left).ne' (hG.fin h hh .left).ne
  have : (volume (Ioo 0 (rl .left h))) ≠ 0 := by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.2 hR).ne'
  obtain ⟨b, hb, hb'⟩ := (((frequently_ae_mem_iff.2 this)).and_eventually k).exists
  have hm : moveStart 2 .left b h ∈ G := hb' ⟨hb.1, hb.2⟩
  have hy := point_neg (hG.fin h hh .left) hb.1 hb.2
  set y := pointAt 2 .left b h
  refine ⟨y, hy.ne, ?_⟩
  have h3 := (hG.inv.nice _ hm).cg
  have h4 := (cg_chart flat h3 (af_edge one_pos (-y) (I := {y}ᶜ) (J := {0}ᶜ) isOpen_compl_singleton fun x hx h0 => hx (by
    have h0 : 1 * x + -y = 0 := h0
    show x = y
    linarith))).1
  have e : chg 2 hWin (af 1 (-y)) (moveStart 2 .left b h) = h := by
    show chg 2 hWin _ (chg 2 hWin (fun z => z + (y : ℂ)) h) = h
    rw [← af_add, chg_comp 2 (show Conf (af 1 y) hWin hWin from S34J1.conf_aff y one_pos) (show Conf (af 1 (-y)) hWin hWin from S34J1.conf_aff (-y) one_pos)]
    have : af 1 y ∘ af 1 (-y) = id := funext fun z => by simp [af]
    rw [this, chg_id]
  rwa [e] at h4

theorem Off.shift (H : Off h) (c : ℝ) : Off (IGBlueprint.shift h c) := by
  obtain ⟨y, hy, H⟩ := H
  exact ⟨y, hy, (cg_add ⟨isOpen_compl_singleton, fun x _ => flat_all.2 x (mem_univ _)⟩ H (w := fun _ => c) continuousOn_const).1⟩

theorem shape_off : ∀ᵐ ω ∂noise, Off (beadShape 2 2 ω) := by
  have h1 : ∀ᵐ q ∂noise.prod (S41.heightLaw (wedgeDrift 2 2)), Off (beadOf 2 (wedgeDrift 2 2) 2 q) := ae_of_ae_map (aemeasurable_beadOf 2 2) two_off
  have hn : S41.heightLaw (wedgeDrift 2 2) ≠ 0 := fun h0 => by
    have mm : Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (-(wedgeDrift 2 2) * m)) := by fun_prop
    have h2 := (withDensity_eq_zero_iff mm.aemeasurable).1 h0
    have h3 : ∀ᵐ m ∂(volume : Measure ℝ), False := h2.mono fun m hm => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hm
    have h3 : (volume : Measure ℝ) = 0 := by simpa using h3
    exact NeZero.ne _ h3
  filter_upwards [Measure.ae_ae_of_ae_prod h1, ae_shift 2] with ω a1 a2
  have := ae_neBot.2 hn
  obtain ⟨m, hm⟩ := a1.exists
  rw [a2 m] at hm
  have := hm.shift (-m)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

/-! ## The bead of weight 3 -/

theorem shape_fl : ∀ᵐ ω ∂noise, Fl (beadShape 2 3 ω) := by
  have s1 : ∀ᵐ Y ∂gaussField hWin latH, ∀ᵐ b ∂twoSided, Off (beadShape 2 2 (b, Y)) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := gaussField hWin latH) (ν := twoSided)).quasiMeasurePreserving.ae shape_off)
  have s2 : ∀ᵐ b ∂twoSided, QLE.Vd.Gd b ∧ S06O2.GoodTwo b := QLE.Vd.ae_gd.and S06O2.ae_goodTwo
  have s3 : ∀ᵐ Y ∂gaussField hWin latH, ∃ b', (QLE.Vd.Gd b' ∧ S06O2.GoodTwo b') ∧ Off (beadShape 2 2 (b', Y)) :=
    s1.mono fun Y hY => (s2.and hY).exists
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : TwoSided × HField → TwoSided) noise twoSided := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : TwoSided × HField → HField) noise (gaussField hWin latH) := Measure.quasiMeasurePreserving_snd
  filter_upwards [q1.ae s2, q2.ae s3, nice_shape 3] with ω a1 a2 a3
  obtain ⟨b', ⟨c1, c2⟩, y, hy, c3⟩ := a2
  obtain ⟨k1, k2⟩ := shape_cross a1.1 c1 a1.2 c2 hy c3 a3.cg
  have k2 : cl (beadShape 2 3 ω) = cr (beadShape 2 3 ω) := k2
  refine ⟨k1, fun x => by rw [k2]; exact a3.atom x, fun O hO hn => ?_⟩
  rw [k2]
  have ho : IsOpen (O ∩ {0}ᶜ) := hO.inter isOpen_compl_singleton
  have hd : (O ∩ {0}ᶜ).Nonempty := (dense_compl_singleton (0 : ℝ)).inter_open_nonempty O hO hn
  exact (a3.full _ ho hd inter_subset_right).trans_le (measure_mono inter_subset_left)

/-- All affine charts and all constants. -/
def mw (q : HField × ℝ × ℝ × ℝ) : HField := IGBlueprint.shift (chg 2 hWin (af (Real.exp q.2.1) q.2.2.2) q.1) q.2.2.1

theorem measurable_mw : Measurable mw := by
  have m1 : Measurable fun q : HField × ℝ × ℝ × ℝ => chg 2 hWin (For.affChart (Real.exp q.2.1) q.2.2.2) q.1 :=
    S34J1.measurable_aff (Ω := ℝ × ℝ × ℝ) 2 (a := fun g => Real.exp g.1) (b := fun g => g.2.2) (Real.measurable_exp.comp measurable_fst)
      measurable_snd.snd fun g => Real.exp_pos _
  exact P291.measurable_sh.comp (m1.prodMk measurable_snd.snd.fst)

theorem af_af {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t y : ℝ) (h : HField) :
    chg 2 hWin (af a t) (chg 2 hWin (af b y) h) = chg 2 hWin (af (a * b) (b * t + y)) h := by
  rw [chg_comp 2 (show Conf (af b y) hWin hWin from S34J1.conf_aff y hb) (show Conf (af a t) hWin hWin from S34J1.conf_aff t ha)]
  refine congrFun (congrArg _ (funext fun z => ?_)) h
  simp only [Function.comp_apply, af]
  push_cast; ring

theorem af_one (h : HField) : chg 2 hWin (af 1 0) h = h := by rw [af_mul, dil_one]

theorem exists_fl : ∃ G : Set HField, MeasurableSet G ∧ (∀ h ∈ G, Fl h) ∧ (∀ᵐ h ∂D3, h ∈ G) ∧
    (∀ a t : ℝ, 0 < a → ∀ h, chg 2 hWin (af a t) h ∈ G ↔ h ∈ G) ∧ ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G := by
  obtain ⟨G₁, -, h1, h2, -⟩ : ∃ G : Set HField, MeasurableSet G ∧ (∀ h ∈ G, Fl h) ∧ (∀ᵐ h ∂D3, h ∈ G) ∧
      (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) ∧ ∀ c h, IGBlueprint.shift h c ∈ G ↔ h ∈ G :=
    exists_bead (fun _ ha _ => fl_dil ha) (fun _ _ => fl_shift) 3 shape_fl
  have k : ∀ {h : HField} {a : ℝ} (t : ℝ), 0 < a → (Fl (chg 2 hWin (af a t) h) ↔ Fl h) := fun {h a} t ha => by
    refine ⟨fun H => ?_, fun H => H.aff ha t⟩
    have := H.aff (inv_pos.2 ha) (-(t / a))
    rwa [af_af (inv_pos.2 ha) ha, inv_mul_cancel₀ ha.ne', show a * -(t / a) + t = 0 by field_simp; ring, af_one] at this
  obtain ⟨A, a1, a2, a3, a4⟩ := S34J1.exists_inv (ν := (volume : Measure (ℝ × ℝ × ℝ))) measurable_mw (h2.mono h1) fun h g => by
    unfold mw; rw [fl_shift, k _ (Real.exp_pos _)]
  have b1 : ∀ a t : ℝ, 0 < a → ∀ h ∈ A, chg 2 hWin (af a t) h ∈ A := fun a t ha => by
    have q1 : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x + t) volume volume := by
      have m : Measurable fun x : ℝ => a * x := measurable_const_mul a
      have q0 : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume := by
        refine ⟨m, ?_⟩
        rw [Real.map_volume_mul_left ha.ne']
        exact Measure.smul_absolutelyContinuous
      exact (measurePreserving_add_right volume t).quasiMeasurePreserving.comp q0
    refine a4 _ (fun g => (g.1 + Real.log a, g.2.1, a * g.2.2 + t)) ?_ fun h g => ?_
    · exact S34J1.quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving
        (S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id volume) q1)
    · unfold mw
      rw [af_af (Real.exp_pos _) ha, Real.exp_add, Real.exp_log ha]
  have b2 : ∀ c, ∀ h ∈ A, IGBlueprint.shift h c ∈ A := fun c => by
    refine a4 _ (fun g => (g.1, g.2.1 + c, g.2.2)) ?_ fun h g => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id volume)
        (S34J1.quasi_prod (measurePreserving_add_right volume c).quasiMeasurePreserving (Measure.QuasiMeasurePreserving.id volume))
    · unfold mw
      rw [S08J.chg_shift (show Conf (af (Real.exp g.1) g.2.2) hWin hWin from S34J1.conf_aff _ (Real.exp_pos _)), S04C3.shift_shift, add_comm c]
  refine ⟨A, a1, a2, a3, fun a t ha h => ⟨fun k => ?_, b1 a t ha h⟩, fun c h => ⟨fun k => ?_, b2 c h⟩⟩
  · have := b1 a⁻¹ (-(t / a)) (inv_pos.2 ha) _ k
    rwa [af_af (inv_pos.2 ha) ha, inv_mul_cancel₀ ha.ne', show a * -(t / a) + t = 0 by field_simp; ring, af_one] at this
  · have := b2 (-c) _ k
    rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem three_fl : ∀ᵐ h ∂D3, Fl h := by
  obtain ⟨G, -, h1, h2, -⟩ := exists_fl
  exact h2.mono h1

end CriticalFK.P432
