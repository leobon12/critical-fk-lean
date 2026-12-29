import CriticalFK.P432Dc
import CriticalFK.P432Fin
import CriticalFK.P430Mecke
import CriticalFK.P289Geom
import CriticalFK.P437Cut

/-! P432, part 24: the surface with its trunk is almost surely `Fit`, also after the closing mark was moved. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S13R3 (GC meas_GC)
open CriticalFK.S41 (len bank IsCut SeamMatched D1 D2 D3 trunkLaw moveEnd chainBy GoodShape sideLens)
open CriticalFK.P291 (cr)
open CriticalFK.P434 (q3_chain)
open MoT.S16RB (mul)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

/-- One set of surfaces for all laws. -/
theorem exists_set : ∃ G : Set HField, Ok3 G ∧ ∀ᵐ h ∂D2, h ∈ G := by
  obtain ⟨A, hA, a2⟩ := P291.exists_inv 2
  obtain ⟨B, hB, b2⟩ := P291.exists_inv 3
  have hn : ∀ h ∈ A ∪ B, P291.Nice h := fun h hh => hh.elim (hA.nice h) (hB.nice h)
  have hm : MeasurableSet {h : HField | ∀ s, len 2 s h < ⊤} := by
    have e : {h : HField | ∀ s, len 2 s h < ⊤} = ⋂ s, {h | len 2 s h < ⊤} := by ext; simp
    rw [e]; exact MeasurableSet.iInter fun s => measurableSet_lt (P291.measurable_len s) measurable_const
  have h1 : ∀ (a : ℝ), 0 < a → ∀ h, h ∈ A ∪ B → (chg 2 hWin (mulChart (a : ℂ)) h ∈ (A ∪ B) ∩ {h | ∀ s, len 2 s h < ⊤} ↔ h ∈ (A ∪ B) ∩ {h | ∀ s, len 2 s h < ⊤}) :=
    fun a ha h hh => by
      simp only [mem_inter_iff, mem_union, hA.dil a ha h, hB.dil a ha h, mem_setOf_eq, P291.len_dil (hn h hh) _ ha]
  refine ⟨(A ∪ B) ∩ {h | ∀ s, len 2 s h < ⊤}, ⟨⟨⟨(hA.meas.union hB.meas).inter hm, fun h hh => hn h hh.1, fun a ha h => ?_, fun c h => ?_⟩,
    fun h hh => hh.2⟩, ?_⟩, ?_⟩
  · by_cases hh : h ∈ A ∪ B
    · exact h1 a ha h hh
    · refine ⟨fun k => absurd ?_ hh, fun k => absurd k.1 hh⟩
      exact k.1.imp (hA.dil a ha h).1 (hB.dil a ha h).1
  · have e : ∀ s, len 2 s (IGBlueprint.shift h c) < ⊤ ↔ len 2 s h < ⊤ := fun s => by
      have k : ∀ (c : ℝ) (h : HField), len 2 s h < ⊤ → len 2 s (IGBlueprint.shift h c) < ⊤ := fun c h hh => by
        rw [P280.len_shift]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh
      refine ⟨fun hh => ?_, k c h⟩
      have := k (-c) _ hh
      rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this
    simp only [mem_inter_iff, mem_union, hA.shift c h, hB.shift c h, mem_setOf_eq, e]
  · filter_upwards [b2, P434.len_three] with h k1 k2 using ⟨Or.inr k1, k2⟩
  · filter_upwards [a2, P291.len_fin] with h k1 k2 using ⟨Or.inl k1, k2⟩

/-! ## The trunk -/

theorem force_one : S41.Force (-1) := Or.inr rfl
theorem trunk_shape : ∀ᵐ c ∂trunkLaw 2, GoodShape c := by
  rw [P291.trunk_two]; exact (P289.Q5_geometry_of.1 _ _ force_one force_one).mono fun c hc => hc.2
instance trunk_prob : IsProbabilityMeasure (trunkLaw 2) := by rw [P291.trunk_two]; exact P289.Q5_geometry_of.2.2.2 _ _ force_one force_one
instance view_prob : IsProbabilityMeasure S41.viewLaw := P289.Q5_geometry_of.2.2.1
theorem trunk_miss : (∀ z ∈ H, ∀ᵐ c ∂trunkLaw 2, z ∉ c.finiteTrace) ∧ ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂trunkLaw 2, x ∉ c.realTrace := by
  rw [P291.trunk_two]; exact P291.line_miss (by norm_num) (by norm_num)

theorem trunk_good : ∀ᵐ c ∂trunkLaw 2, Good c := trunk_shape.mono fun _ hc => ⟨hc.1, hc.2.1⟩

instance : SFinite D2 := by unfold D2 S41.beadLaw; infer_instance

theorem fit_ae (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) : ∀ᵐ h ∂D2, ∀ᵐ c ∂trunkLaw 2, Fit G h c := by
  refine Measure.ae_ae_of_ae_prod (μ := D2) (ν := trunkLaw 2) (p := fun q => Fit G q.1 q.2) ?_
  have k1 := P291.sides_ok hG.inv h1 (P291.trunk_one q3_chain hG.inv hG.three .right) (P291.trunk_one q3_chain hG.inv hG.three .left)
  have k2 := P291.Q6_match_of h1 q3_chain P289.Q5_geometry_of
  filter_upwards [k1, k2, P291.curve_null (M := D2) trunk_miss.1 trunk_miss.2, Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae trunk_shape] with p q1 q2 q3 q4 q5
  have hc : Good p.2 := ⟨q5.1, q5.2.1⟩
  have he := P291.even_of hG.inv hc q1
  exact ⟨hc, q5.2.2.2.1, q4, q3.2, q2.2.2.1, fun d hd => (he d hd).1, fun d hd => (q2.2.2.2 d hd).2.seam⟩

theorem trunk_dil {a : ℝ} (ha : 0 < a) {p : Curve → Prop} (h : ∀ᵐ c ∂trunkLaw 2, p c) : ∀ᵐ c ∂trunkLaw 2, p (c.map (mul (a : ℂ))) := by
  have m : Measurable fun c : Curve => c.map (dilation a) := N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')
  have e : (trunkLaw 2).map (fun c => c.map (dilation a)) = trunkLaw 2 := by
    rw [P291.trunk_two]; exact S16C2.law_dil (by norm_num) ha
  rw [← e] at h
  exact ae_of_ae_map m.aemeasurable h

theorem fit_dil (hG : Ok3 G) {a : ℝ} (ha : 0 < a) {h : HField} (H : ∀ᵐ c ∂trunkLaw 2, Fit G h c) :
    ∀ᵐ c ∂trunkLaw 2, Fit G (chg 2 hWin (mulChart (a : ℂ)) h) c := by
  filter_upwards [trunk_dil ha H, trunk_good] with c k1 k2 using k1.dil hG.inv ha k2

/-- An invariant Borel set for a property which does not see dilations. -/
theorem exists_inv_set {p : HField → Prop} (hp : ∀ a : ℝ, 0 < a → ∀ h, p h → p (chg 2 hWin (mulChart (a : ℂ)) h)) {μ : Measure HField} [SFinite μ]
    (H : ∀ᵐ h ∂μ, p h) : ∃ A : Set HField, MeasurableSet A ∧ (∀ᵐ h ∂μ, h ∈ A) ∧
    (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart (a : ℂ)) h ∈ A ↔ h ∈ A) ∧ ∀ h ∈ A, p h := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp : ∀ a : ℝ, 0 < a → ∀ h, p (chg 2 hWin (mulChart (a : ℂ)) h) ↔ p h := fun a ha h => by
    refine ⟨fun k => ?_, hp a ha h⟩
    have := hp _ (inv_pos.2 ha) _ k
    rwa [P291.dil_inv ha] at this
  let T : HField × ℝ → HField := fun q => chg 2 hWin (mulChart (Real.exp q.2 : ℝ)) q.1
  have mT : Measurable T := S13K.measurable_dil 2
  obtain ⟨A, a1, a2, a3, a4⟩ := S34J1.exists_inv (ν := (volume : Measure ℝ)) mT H fun h g => hp _ (Real.exp_pos _) h
  have b1 : ∀ a : ℝ, 0 < a → ∀ h ∈ A, chg 2 hWin (mulChart (a : ℂ)) h ∈ A := fun a ha => by
    refine a4 _ (fun g => g + Real.log a) (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving fun h g => ?_
    show chg 2 hWin (mulChart (Real.exp g : ℝ)) (chg 2 hWin (mulChart (a : ℂ)) h) = chg 2 hWin (mulChart (Real.exp (g + Real.log a) : ℝ)) h
    rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half (Real.exp_pos _)), Real.exp_add, Real.exp_log ha, ← Complex.ofReal_mul, mul_comm a]
  refine ⟨A, a1, a3, fun a ha h => ⟨fun k => ?_, b1 a ha h⟩, fun h hh => a2 h hh⟩
  have := b1 a⁻¹ (inv_pos.2 ha) _ k
  rwa [P291.dil_inv ha] at this

/-- The input: a field with a mark by length on the left bank. -/
def Nk : Measure (HField × ℝ) := (D2.prod volume).restrict {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1}

theorem end_ae {A : Set HField} (mA : MeasurableSet A) (h2 : ∀ᵐ h ∂D2, h ∈ A) (hd : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart (a : ℂ)) h ∈ A ↔ h ∈ A) :
    ∀ᵐ p ∂Nk, moveEnd 2 .left p.2 p.1 ∈ A := by
  have mg : Measurable (Aᶜ.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator mA.compl
  obtain ⟨φ, mφ, hφ⟩ := P430.exists_onBead mg fun s hs h => by
    show Aᶜ.indicator (1 : HField → ℝ≥0∞) (chg 2 hWin (mulChart (s : ℂ)) h) = _
    by_cases hh : h ∈ A
    · rw [indicator_of_notMem (show chg 2 hWin (mulChart (s : ℂ)) h ∉ Aᶜ from fun k => k ((hd s hs h).2 hh)),
        indicator_of_notMem (show h ∉ Aᶜ from fun k => k hh)]
    · rw [indicator_of_mem (show chg 2 hWin (mulChart (s : ℂ)) h ∈ Aᶜ from fun k => hh ((hd s hs h).1 k)), indicator_of_mem (show h ∈ Aᶜ from hh)]; rfl
  have h := (P430.Q7_marks_of.2.2 (fun q => φ q.1) (mφ.comp measurable_fst)).1
  simp only [hφ] at h
  have h0 : ∫⁻ h, (∫⁻ b in Ioo 0 (sideLens 2 h).2, Aᶜ.indicator (1 : HField → ℝ≥0∞) h) ∂D2 = 0 := by
    refine (lintegral_congr_ae (h2.mono fun h hh => ?_)).trans lintegral_zero
    simp [indicator_of_notMem (show h ∉ Aᶜ from fun k => k hh)]
  have h3 : ∫⁻ p, Aᶜ.indicator (1 : HField → ℝ≥0∞) (moveEnd 2 .left p.2 p.1) ∂Nk = 0 := h.trans h0
  have m := mg.comp P430.measurable_moveEnd
  filter_upwards [(lintegral_eq_zero_iff m).1 h3] with p hp
  by_contra hn
  exact one_ne_zero ((indicator_of_mem (show moveEnd 2 .left p.2 p.1 ∈ Aᶜ from hn) (1 : HField → ℝ≥0∞)).symm.trans hp)

/-- The sides, as a Borel function. -/
theorem exists_sd : ∃ S : HField × Curve → Cn × Cn, Measurable S ∧ ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c) := by
  let K : Set (Fin 1 → Curve) := {c | c 0 ∈ GC}
  have hK : MeasurableSet K := (measurable_pi_apply 0) meas_GC
  have hKD : MeasurableSet {d : P437.D1 | d.2 ∈ K} := measurable_snd hK
  have h1 := fun i => S13C2.measurable_sector 2 hK (fun c hc i => P437.goodW hc i) i
  have h4 : ∀ z : {d : P437.D1 // d.2 ∈ K}, S13C0.Labelled (RawChain.single z.1) ∧ ∀ j l h c, RawChain.single z.1 j = some (l, h, c) → c ∈ K :=
    fun z => by
      refine ⟨S13C0.labelled_single _, fun j l h c e => ?_⟩
      obtain ⟨-, e'⟩ := S13C0.single_eq e
      have := z.2; rw [e'] at this; exact this
  have h5 : Measurable fun z : {d : P437.D1 // d.2 ∈ K} => (⟨RawChain.single z.1, h4 z⟩ :
      {r : RawChain P437.D1 // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ K}) :=
    (RawChain.measurable_single.comp measurable_subtype_coe).subtype_mk
  have h6 : Measurable fun z : {d : P437.D1 // d.2 ∈ K} => P437.sd z.1 := ((h1 0).comp h5).prodMk ((h1 1).comp h5)
  have : Nonempty (Cn × Cn) := ⟨(Chain.mk fun _ => none, Chain.mk fun _ => none)⟩
  obtain ⟨T, hT, e⟩ := (MeasurableEmbedding.subtype_coe hKD).exists_measurable_extend h6 fun _ => this
  exact ⟨fun p => T (P437.uu p), hT.comp P437.meas_uu, fun h c hc => congrFun e ⟨P437.uu (h, c), hc⟩⟩

end CriticalFK.P432
