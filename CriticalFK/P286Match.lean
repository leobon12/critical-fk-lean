import CriticalFK.P286Pair
import CriticalFK.P286Each
import MoT.Sk15JoinG

/-! P286, 31: **Q1, one disk**, without hypotheses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S13V MoT.S12E1
open CriticalFK.S41 (NearBelow lenM len bank chainPos SeamMatched CutMatch GoodCut beadLaw trunkLaw disksLaw chainLaw chainWeight)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {i : ℕ} {s : Side}

/-- Positive finite area and lengths. -/
def Fat (γ : ℝ) (g : HField) : Prop := 0 < qArea γ g univ ∧ qArea γ g univ < ⊤ ∧ ∀ s, 0 < bankTotal γ g s ∧ bankTotal γ g s < ⊤

theorem area_eq (h : NearBelow γ) (g : HField) : S41.area γ g = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • qArea γ g := ite_eq_right h.2.ne

theorem unit_pos (h : NearBelow γ) : (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ 0 ∧ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by have := h.2; linarith)).ne'⟩

theorem one_eq' {j : ℕ} {l : ℝ} {g : HField} {c : Fin 1 → Curve} (h : one r i j = some (l, g, c)) : j = 0 ∧ g = fld r i ∧ c = fun _ => crv r i := by
  have h0 := one_some.1 (show (one r i j).isSome by rw [h]; rfl)
  subst h0
  have : one r i 0 = some (0, fld r i, fun _ => crv r i) := by simp [one, RawChain.single]
  rw [this] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem good_one (hn : NearBelow γ) (hc : S12G.ChordGeom (γ ^ 2) (wsT γ) (crv r i)) (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d)
    (hi : (r i).isSome) (hf : Fat γ (fld r i)) : GoodCut γ (fld r i, crv r i) := by
  obtain ⟨c0, c1⟩ := cu_pos hn
  obtain ⟨a0, a1⟩ := unit_pos hn
  obtain ⟨l₀, el⟩ := bead_eq hi
  refine ⟨hc.simple, hc.chord, ⟨fun s => sub (d s) i, fun s => sub_of (h s) hi⟩, fun d' h' => ⟨fun j l g c hj U hU => ?_, ?_⟩⟩
  · obtain ⟨-, -, rfl⟩ := one_eq' hj
    exact Sk15.pieces_unique (d := d') h' hj hc hU
  have h'' : IsCut γ (one r i) d' := h'
  -- the piece in a list of the chain
  have key : ∀ s m l' g, (d' s).out m = some (l', g) → ∃ d₂, IsCut γ r d₂ ∧ ∃ m₂ l₂, (d₂ s).out m₂ = some (l₂, g) ∧ r ((d₂ s).idx m₂) = some (l₀, fld r i, fun _ => crv r i) ∧
      (∀ t : ℝ, ((d₂ s).piece m₂).F (realPt t) = ((d' s).piece m).F (realPt t)) ∧ ∀ z ∈ H, ((d₂ s).piece m₂).F (pt z) = ((d' s).piece m).F (pt z) := by
    intro s m l' g hg'
    have hm : ((d' s).out m).isSome := by rw [hg']; rfl
    have hL := listed (chords_one hg hi) (h'' s)
    have h0 := idx_one hL hm
    have hq := (hL.piece m hm).2
    rw [h0, crv_one] at hq
    obtain ⟨d₂, k1, -, m₂, k2, k3, k4, k5, k6⟩ := rechart' hg h hi hq
    obtain ⟨l₂, k7⟩ := some_eq k2
    refine ⟨d₂, k1, m₂, l₂, ?_, k3 ▸ el, k4, k5⟩
    rw [k7, k6]
    have := field_piece (h'' s) hm
    rw [h0, fld_one, fieldAt_eq hg'] at this
    rw [this]
  refine ⟨seam_one hn hg hall h hi h'', fun s m l' g hg' l g₀ c hj B hB hBm => ?_, fun j l g c hj => ?_, fun j l g c hj => ?_,
    fun s m l' g hg' l g₀ c hj B hB hBm => ?_, fun j l g c hj => ?_, fun s m l' g hg' t => ?_⟩
  · obtain ⟨-, rfl, -⟩ := one_eq' hj
    obtain ⟨d₂, k1, m₂, l₂, k2, k3, k4, -⟩ := key s m l' g hg'
    have e := (hall d₂ k1).outer s m₂ l₂ g k2 _ _ _ k3 B hB hBm
    have e2 : outerImage ((d₂ s).piece m₂).F s B = outerImage ((d' s).piece m).F s B := by
      ext v; exact exists_congr fun x => and_congr_right fun _ => by rw [k4]
    rw [bank_eq hn, lenM_eq hn, Measure.smul_apply, Measure.smul_apply, e, e2]
  · obtain ⟨-, rfl, rfl⟩ := one_eq' hj
    refine ⟨?_, fun s => ?_⟩
    · rw [lenM_eq hn, Measure.smul_apply]
      exact (congrArg _ ((hall d h).contact i _ _ _ el).2).trans (smul_zero _)
    · rw [len_eq hn]
      exact ⟨ENNReal.mul_pos c0.ne' (hf.2.2 s).1.ne', ENNReal.mul_lt_top c1.lt_top (hf.2.2 s).2⟩
  · obtain ⟨-, rfl, rfl⟩ := one_eq' hj
    exact hc.null
  · obtain ⟨-, rfl, -⟩ := one_eq' hj
    obtain ⟨d₂, k1, m₂, l₂, k2, k3, -, k5⟩ := key s m l' g hg'
    have e := (hall d₂ k1).area s m₂ l₂ g k2 _ _ _ k3 B hB hBm
    have e2 : localCoord ((d₂ s).piece m₂).F '' B = localCoord ((d' s).piece m).F '' B :=
      image_congr fun z hz => congrArg value (k5 z (hB hz))
    rw [area_eq hn, area_eq hn, Measure.smul_apply, Measure.smul_apply, e, e2]
  · obtain ⟨-, rfl, rfl⟩ := one_eq' hj
    rw [area_eq hn, Measure.smul_apply, Measure.smul_apply]
    refine ⟨(congrArg _ ((hall d h).lost i _ _ _ el).2).trans (smul_zero _), ?_, ?_⟩
    · exact ENNReal.mul_pos a0 hf.1.ne'
    · exact ENNReal.mul_lt_top a1.lt_top hf.2.1
  · obtain ⟨d₂, k1, m₂, l₂, k2, -⟩ := key s m l' g hg'
    obtain ⟨b1, b2⟩ := (hall d₂ k1).diffuse s m₂ l₂ g k2 t
    rw [bank_eq hn]
    refine ⟨fun x => ?_, fun B hB ho hne => ?_⟩
    · rw [Measure.smul_apply, b1 x, smul_zero]
    · rw [Measure.smul_apply]; exact ENNReal.mul_pos c0.ne' (b2 B hB ho hne).ne'

/-! ## The laws -/

theorem ae_fat (h : NearBelow γ) : ∀ᵐ g ∂beadLaw γ 2, Fat γ g := by
  have hc := drift_two (near h).1
  have h1 := ((S04C1.tails (near h).1).2.1 _ hc).1
  rw [bead_meas hc] at h1
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hc).ne').1 h1

/-- All beads are good. -/
theorem ae_all (h : NearBelow γ) : ∀ᵐ r ∂disksLaw γ, ∀ i, (r i).isSome → GoodCut γ (fld r i, crv r i) := by
  have := P281.sigma_bead (drift_two (near h).1)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  obtain ⟨G, -, hG, -, hm, hgeo⟩ := ae_geo h
  have hf : ∀ᵐ r ∂disksLaw γ, ∀ i, (r i).isSome → Fat γ (fld r i) := by
    have hs := P284.std_field
    unfold disksLaw
    refine P284.ae_push' S15O1.measurable_attach ?_
    rw [chain_two]
    refine (Measure.quasiMeasurePreserving_fst.ae (S04J0.ae_mark (beadLaw γ 2) (ae_fat h))).mono fun x hx i hi => ?_
    obtain ⟨⟨l, y⟩, e⟩ := Option.isSome_iff_exists.1 ((attach_some (p := x)).1 hi)
    have e2 : fld (attach x) i = y := by simp [fld, fieldAt, forget, RawChain.map, attach, e]
    rw [e2]; exact (hx i l y e).2
  filter_upwards [hm, hgeo (cu_pos h).1 (cu_pos h).2, hf] with r h1 h2 h3 i hi
  have hc : ∀ i, (r i).isSome → S12G.ChordGeom (γ ^ 2) (wsT γ) (crv r i) := fun i hi => by
    obtain ⟨l, e⟩ := bead_eq hi
    have h4 : (fun _ : Fin 1 => crv r i) ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := h2.dom.2 i l (fld r i) (fun _ => crv r i) e
    exact hG _ h4
  obtain ⟨d, hd⟩ := h2.dom.cut (γ := γ) hG
  exact good_one h (hc i hi) (fun j hj => ⟨⟨(hc j hj).simple, (hc j hj).chord⟩, (hc j hj).null⟩) h1 hd hi (h3 i hi)

theorem Q1_match_of : S41.Q1_match := fun γ h => by
  have := P284.std_field
  have := P281.sigma_bead (drift_two (near h).1)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  have h1 := ae_all h
  unfold disksLaw at h1
  rw [chain_two] at h1
  have h2 := each (beadLaw γ 2) (oneCurve (trunkLaw γ)) (p := fun q => GoodCut γ (q.1, q.2 0))
    ((ae_of_ae_map S15O1.measurable_attach.aemeasurable h1).mono fun x hx i l y e => by
      have h3 := hx i ((attach_some (p := x)).2 (by rw [e]; rfl))
      have e2 : fld (attach x) i = y := by simp [fld, fieldAt, forget, RawChain.map, attach, e]
      have e3 : crv (attach x) i = x.2 i 0 := by simp [crv, Sk13.curveAt, attach, e]
      rwa [e2, e3] at h3)
  have mD : Measurable (Prod.map id fun c : Fin 1 → Curve => c 0 : HField × (Fin 1 → Curve) → HField × Curve) :=
    measurable_id.prodMap (measurable_pi_apply 0)
  have h4 := P284.ae_push' (p := GoodCut γ) mD h2
  have e : (oneCurve (trunkLaw γ)).map (fun c : Fin 1 → Curve => c 0) = trunkLaw γ := by
    unfold oneCurve
    rw [Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
    exact Measure.map_id
  rwa [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, e] at h4

end CriticalFK.P286
