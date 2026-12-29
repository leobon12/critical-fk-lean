import CriticalFK.P286Geo
import CriticalFK.P284Chain
import CriticalFK.P281Chain
import MoT.S12NC
import MoT.Sk15JoinA
import MoT.S15B2

/-! P286, 12: almost every chain of disks with trunks is good in the sense of `Geo`; the law of its two sectors. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw disksLaw trunkLaw noise heightLaw)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ}

theorem near (h : NearBelow γ) : γ ∈ Ioo (0 : ℝ) 2 ∧ 0 < chainWeight γ ∧ chainWeight γ < γ ^ 2 / 2 ∧ 2 * chainWeight γ < γ ^ 2 / 2 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 3).trans_lt h.1
  have h1 : 3 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [h.1, Real.sqrt_nonneg 3]
  have h2 : γ ^ 2 < 4 := by nlinarith [h.2]
  unfold chainWeight
  exact ⟨⟨h0, h.2⟩, by linarith, by linarith, by linarith⟩

theorem drift_two (h : γ ∈ Ioo (0 : ℝ) 2) : 0 < wedgeDrift γ 2 := by
  unfold wedgeDrift; exact div_pos (by nlinarith [h.1, h.2]) h.1

theorem two_eq : γ ^ 2 - 2 * chainWeight γ = 2 := by unfold chainWeight; ring

/-! ## Labels -/

/-- The labels are positive, different and dense. -/
def Lbl {X : Type} (r : RawChain X) : Prop :=
  S13C0.Labelled r ∧ (∀ i, (r i).isSome → 0 < lab r i) ∧ ∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b

theorem beadLaw_top {W : ℝ} (hc : 0 ≤ wedgeDrift γ W) : beadLaw γ W univ = ⊤ := by
  unfold beadLaw
  rw [Measure.map_apply_of_aemeasurable (S41.aemeasurable_beadOf γ W) MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
    measure_univ, one_mul]
  refine top_le_iff.1 ?_
  calc ⊤ = ∫⁻ _ in Iic (0 : ℝ), 1 := by simp
    _ ≤ ∫⁻ m in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) := setLIntegral_mono' measurableSet_Iic fun m (hm : m ≤ 0) => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    _ ≤ ∫⁻ m, ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) := setLIntegral_le_lintegral _ _
    _ = _ := by rw [S41.heightLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

theorem ae_lbl {X : Type} [MeasurableSpace X] [Inhabited X] (ν : Measure X) [SigmaFinite ν] (h : ν univ = ⊤) :
    ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), Lbl r := by
  filter_upwards [S04J0.ae_mark ν (p := fun _ => True) (.of_forall fun _ => trivial), S04J0.ae_labels_ne ν, S04J0.ae_dense ν h] with r h1 h2 h3
  refine ⟨fun i j hi hj e => ?_, fun i hi => ?_, fun a b ha hab => ?_⟩
  · obtain ⟨⟨s, x⟩, e1⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨⟨t, y⟩, e2⟩ := Option.isSome_iff_exists.1 hj
    rw [lab_some' e1, lab_some' e2] at e
    simp only at e
    subst e
    exact h2 i j s x y e1 e2
  · obtain ⟨⟨s, x⟩, e1⟩ := Option.isSome_iff_exists.1 hi
    rw [lab_some' e1]; exact (h1 i s x e1).1
  · obtain ⟨n, s, y, e, hs⟩ := h3 a b ha hab
    exact ⟨n, by rw [e]; rfl, by rw [lab_some' e]; exact hs⟩

theorem attach_some {p : RawChain HField × (ℕ → Fin 1 → Curve)} {i : ℕ} : (attach p i).isSome ↔ (p.1 i).isSome := by simp [attach]
theorem lab_attach (p : RawChain HField × (ℕ → Fin 1 → Curve)) (i : ℕ) : lab (attach p) i = lab p.1 i := by
  simp only [lab, attach]; cases p.1 i <;> rfl

theorem lbl_attach {p : RawChain HField × (ℕ → Fin 1 → Curve)} (h : Lbl p.1) : Lbl (attach p) := by
  refine ⟨fun i j hi hj e => ?_, fun i hi => ?_, fun a b ha hab => ?_⟩
  · rw [lab_attach, lab_attach] at e
    exact h.1 i j (attach_some.1 hi) (attach_some.1 hj) e
  · rw [lab_attach]; exact h.2.1 i (attach_some.1 hi)
  · obtain ⟨i, hi, hl⟩ := h.2.2 a b ha hab
    exact ⟨i, attach_some.2 hi, by rw [lab_attach]; exact hl⟩

/-! ## The beads of a wedge -/

theorem ae_fine {w : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {c : ℝ≥0∞} (hc : 0 < c) (hc' : c ≠ ⊤) (s : Side) :
    ∀ᵐ r ∂thinRaw γ w, Fine (fl c γ s) (r.map (Bead.of γ)) := by
  have h1 := MoT.GEN.ae_wedge_area_length hγ hw
  rw [show rawWedge γ w = thinRaw γ w from ite_eq_right (not_le.2 hw')] at h1
  filter_upwards [h1, S04J0.labels_sizes_sums hγ hw hw'] with r h1 h2
  have e : ∀ {i}, (r i).isSome → entry (fl c γ s) (r.map (Bead.of γ)) i = c * bankTotal γ (fieldAt r i) s := fun {i} hi => by
    rw [entry_map hi]
    obtain ⟨⟨l, h⟩, hr⟩ := Option.isSome_iff_exists.1 hi
    have hf : fieldAt r i = h := by simp [fieldAt, hr]
    rw [hf]
    exact congrArg _ (beadLen_eq fun a ha => S13R3.bank_dil (h1 i l h hr).2.1 ha s)
  refine ⟨fun i j hi hj h => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [S15A4.lab_map, S15A4.lab_map] at h
    exact h2.2.1 i j (S15A4.map_isSome.1 hi) (S15A4.map_isSome.1 hj) h
  · have hi' := S15A4.map_isSome.1 hi
    have h3 := (h2.1 i hi').2 (.len s)
    rw [e hi']
    exact ⟨ENNReal.mul_pos hc.ne' h3.1.ne', ENNReal.mul_lt_top hc'.lt_top h3.2⟩
  · have h3 := (h2.2.2.2 (.len s)).1 (lab r i)
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hc'.lt_top h3)
    unfold rawPre
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : (r j).isSome ∧ lab r j < lab r i
    · rw [ite_eq_left ⟨S15A4.map_isSome.2 hj.1, by rw [S15A4.lab_map, S15A4.lab_map]; exact hj.2⟩, ite_eq_left ⟨hj.1, hj.2.le⟩, e hj.1]
      exact le_rfl
    · rw [ite_eq_right fun h => hj ⟨S15A4.map_isSome.1 h.1, by have := h.2; rwa [S15A4.lab_map, S15A4.lab_map] at this⟩]
      exact zero_le

/-! ## The chain of disks -/

theorem trunk_eq (h : NearBelow γ) : asProb (oneCurve (adjLaw (γ ^ 2) (chainWeight γ - 2) (chainWeight γ - 2))) = oneCurve (trunkLaw γ) := by
  obtain ⟨hγ, hw, -, -⟩ := near h
  exact asProb_adjLaw hγ hw hw

theorem trunk_prob (h : NearBelow γ) : IsProbabilityMeasure (trunkLaw γ) := by
  obtain ⟨hγ, hw, -, -⟩ := near h
  have := hγ.1
  exact MoT.S12N.prob_adj ⟨by positivity, by nlinarith [hγ.1, hγ.2]⟩ (by linarith) (by linarith)

theorem disks_eq (h : NearBelow γ) : cutAux γ (chainWeight γ) (chainWeight γ) (chainLaw γ (2 * chainWeight γ)) = disksLaw γ := by
  unfold cutAux decorate disksLaw
  rw [trunk_eq h]

theorem disks_rep (h : NearBelow γ) : Represents γ (chainWeight γ + chainWeight γ) (chainLaw γ (2 * chainWeight γ)) := by
  obtain ⟨hγ, hw, -, hw2⟩ := near h
  refine (represents_iff hγ (add_pos hw hw) _).2 ⟨(measurable_plainBeads γ).aemeasurable, ?_⟩
  rw [P284.thin_eq hγ (by rw [two_eq]; exact drift_two hγ), ← two_mul]
  unfold wedge
  rw [show rawWedge γ (2 * chainWeight γ) = thinRaw γ (2 * chainWeight γ) from ite_eq_right (not_le.2 hw2)]

theorem chain_two : chainLaw γ (2 * chainWeight γ) = poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ 2)) := by
  unfold chainLaw; congr 2; rw [two_eq]

instance disks_prob : IsProbabilityMeasure (chainLaw γ (2 * chainWeight γ)) := inferInstance

theorem ae_disks_lbl (h : NearBelow γ) : ∀ᵐ r ∂disksLaw γ, Lbl r := by
  obtain ⟨hγ, hw, -, hw2⟩ := near h
  have := P284.std_field
  have hd := drift_two hγ
  have := P281.sigma_bead hd
  have h1 : ∀ᵐ r ∂chainLaw γ (2 * chainWeight γ), Lbl r := by
    rw [chain_two]
    exact ae_lbl _ (beadLaw_top hd.le)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  have h2 : ∀ᵐ p ∂(chainLaw γ (2 * chainWeight γ)).prod (Measure.infinitePi fun _ : ℕ => oneCurve (trunkLaw γ)), Lbl p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h1
  exact P284.ae_push' S15O1.measurable_attach (h2.mono fun p hp => lbl_attach hp)

/-- Side weights of the trunk. -/
def wsT (γ : ℝ) (s : Side) : ℝ := s.select (chainWeight γ - 2) (chainWeight γ - 2)

/-- **Almost every chain is good**, and its sectors are independent wedges. -/
theorem ae_geo (h : NearBelow γ) : ∃ G : Set Curve, MeasurableSet G ∧ (∀ c ∈ G, S12G.ChordGeom (γ ^ 2) (wsT γ) c) ∧
    (disksLaw γ).map (SS γ G) = (wedge γ (chainWeight γ)).prod (wedge γ (chainWeight γ)) ∧
    (∀ᵐ r ∂disksLaw γ, ∀ d, Anc.IsCut γ r d → Matches γ r d) ∧
    ∀ {c : ℝ≥0∞}, 0 < c → c ≠ ⊤ → ∀ᵐ r ∂disksLaw γ, Geo c γ G r := by
  obtain ⟨hγ, hw, hw', hw2⟩ := near h
  obtain ⟨G, hG, hGm, hGQ⟩ := (ae_geom hγ hw hw).exists_measurable_mem
  have hT := MoT.Sk13.text_13_3 hγ hw hw (disks_rep h)
  rw [disks_eq h] at hT
  obtain ⟨hlaw, hmat, -⟩ := hT
  have h1 : ∀ᵐ r ∂disksLaw γ, ∀ i l h c, r i = some (l, h, c) → c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := by
    have h2 := S13S1.ae_beads (γ := γ) hγ (n := 1) (v := ![chainWeight γ, chainWeight γ]) (by intro i; fin_cases i <;> exact hw)
      (ρ := chainLaw γ (2 * chainWeight γ)) (p := fun c => c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G) (by
        rw [SRO4.fanLaw_one hγ hw hw]; exact S15O1.ae_oneCurve hGm hG)
    rw [SRO4.fanLaw_one hγ hw hw] at h2
    rw [← disks_eq h]; exact h2
  have h3 : ∀ᵐ r ∂disksLaw γ, Dom G r := by
    filter_upwards [h1, ae_disks_lbl h] with r a b using ⟨b.1, a⟩
  have e1 : (disksLaw γ).map (SS γ G) = (wedge γ (chainWeight γ)).prod (wedge γ (chainWeight γ)) := by
    rw [← auxLaw_eq hγ hw, ← hlaw.2]
    exact Measure.map_congr (h3.mono fun r hr => ite_eq_left hr)
  refine ⟨G, hGm, hGQ, e1, hmat.mono fun r hr => hr.2, fun {c} hc hc' => ?_⟩
  have hSS := meas_SS (γ := γ) hGm hGQ
  have hf : ∀ s, ∀ᵐ C ∂wedge γ (chainWeight γ), FineC (fl c γ s) C := fun s => by
    unfold wedge
    rw [show rawWedge γ (chainWeight γ) = thinRaw γ (chainWeight γ) from ite_eq_right (not_le.2 hw'),
      ae_map_iff (measurable_plainBeads γ).aemeasurable (meas_fineC (meas_fl c γ s))]
    exact (ae_fine hγ hw hw' hc hc' s).mono fun r hr => ⟨_, rfl, hr⟩
  have h4 : ∀ᵐ x ∂(disksLaw γ).map (SS γ G), FineC (fl c γ .right) x.1 ∧ FineC (fl c γ .left) x.2 := by
    rw [e1]
    exact (Measure.quasiMeasurePreserving_fst.ae (hf .right)).and (Measure.quasiMeasurePreserving_snd.ae (hf .left))
  filter_upwards [h3, ae_disks_lbl h, hmat, ae_of_ae_map hSS.aemeasurable h4] with r a b m f
  have hg : ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom (γ ^ 2) (wsT γ) (c 0) := fun i l h c e => hGQ _ (a.2 i l h c e)
  exact ⟨a, ⟨fun d hd => S15B2.side_ok hg hd (m.2 d hd), fun d hd => (m.2 d hd).seam⟩, b.2.1, b.2.2, f.1, f.2⟩

end CriticalFK.P286
