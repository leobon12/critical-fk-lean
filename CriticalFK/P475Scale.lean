import CriticalFK.P231FieldGood
import CriticalFK.S43Statements

/-! P475, part 1: the scaling facts of P231 (`ae_scaled`, `ae_allScale`, `exists_goodQuad`), from `S43.U6_1a` in the place of `S10.U6_1a`.
Word for word the proofs of `P231LineLoops`, `P231LineScale`, `P231LineGood`, `P231FieldGood`: they use the second clause only, which is
the same in both texts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical ComplexConjugate
namespace CriticalFK.P475
open P231
open S05
open S04 (DiskAut autMap)
open S43 (U6_1a)
open S10 (CellIndex cell twoValued heightGap rawCell IsDirichletDomain JordanConformalMap)
open S44 (trunkAt loopLayer filling turn line zeroLaw toHalf crit chordField GoodMarks IsTour)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The two-valued set of the moved field: trace and labels. -/
theorem layer_push (h1 : U6_1a) {f : ℂ → ℂ} (hf : JordanConformalMap f dWin) (hD : IsDirichletDomain dWin) {m a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m), let A := twoValued dWin m a b (P212.pull (P212.conf hf) k)
      (P212.Inside A ∧ (twoValued dWin m a b k).trace = (P212.pushL f A).trace ∧
        ∀ n, CellIndex dWin (P212.pushL f A) n → (P212.pushL f A).label n = (twoValued dWin m a b k).label n) := by
  have hF := (h1.2.1 dWin hD m a b ha hb hab).1
  have hU := P202.admissible_of_dirichlet hD
  have hG := P212.push_map hf hU hU hF
  have h := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable ((h1.2.1 dWin hD m a b ha hb hab).2 _ hG.2)
  filter_upwards [h, P212.ae_pull (P212.conf hf) hU (P212.map_spec hF).1] with k hk hi
  exact ⟨P212.inside_of_valid hi.1, hk.1.symm, hk.2⟩

/-- **Cells and labels**, without the numbers of the cells. -/
theorem cells_push (h1 : U6_1a) {f : ℂ → ℂ} (hf : JordanConformalMap f dWin) (hD : IsDirichletDomain dWin) {m a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => m), ∀ n, CellIndex dWin (twoValued dWin m a b k) n →
      ∃ j, CellIndex dWin (twoValued dWin m a b (P212.pull (P212.conf hf) k)) j ∧
        points (cell dWin (twoValued dWin m a b k) n) = f '' points (cell dWin (twoValued dWin m a b (P212.pull (P212.conf hf) k)) j) ∧
        (twoValued dWin m a b k).label n = (twoValued dWin m a b (P212.pull (P212.conf hf) k)).label j := by
  filter_upwards [layer_push h1 hf hD ha hb hab (m := m)] with k hk n hn
  obtain ⟨hA, ht, hl⟩ := hk
  set A := twoValued dWin m a b (P212.pull (P212.conf hf) k)
  have hc : ∀ i, (CellIndex dWin (twoValued dWin m a b k) i ↔ CellIndex dWin (P212.pushL f A) i) ∧
      cell dWin (twoValued dWin m a b k) i = cell dWin (P212.pushL f A) i := fun i => by
    have e : ∀ j, rawCell dWin (twoValued dWin m a b k) j = rawCell dWin (P212.pushL f A) j := fun j => by unfold rawCell; rw [ht]
    have e1 : CellIndex dWin (twoValued dWin m a b k) i ↔ CellIndex dWin (P212.pushL f A) i := by unfold CellIndex; simp only [ht, e]
    refine ⟨e1, ?_⟩
    unfold cell; simp only [e1, e]
  have hn' := (hc n).1.1 hn
  obtain ⟨j, h2, h3, h4⟩ := P212.cell_push hf hA hn'
  exact ⟨j, h2, by rw [(hc n).2]; exact h3, by rw [← hl n hn', h4]⟩

/-- **The loops of the dilated field.** -/
theorem ae_loops (h1 : U6_1a) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ h ∂zeroLaw, ∀ n, CellIndex dWin (loopLayer h) n →
    ∃ j, CellIndex dWin (loopLayer (dil ρ h)) j ∧ filling h n = (fun z => (ρ : ℂ) * z) '' filling (dil ρ h) j ∧
      turn h n = turn (dil ρ h) j := by
  have hg : 0 < heightGap := S10.heightGap_pos
  have h := cells_push h1 (jordan_aut (dilAut hρ)) S10.round_isDirichletDomain (m := 0) (a := 2 * heightGap) (b := 2 * heightGap)
    (by linarith) (by linarith) (by linarith)
  rw [← P213.map_pullAdd_zero toHalf_onto IGBlueprint.Lib.N7_1F.hWin_adm] at h
  have hm : Measurable (pullAdd (U := hWin) dWin toHalf (fun _ => 0)) :=
    P213.measurable_pullAdd toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
  refine (ae_of_ae_map hm.aemeasurable h).mono fun k hk n hn => ?_
  have cA := P88.conf_aut (dilAut hρ)
  have cd := dil_conf hρ
  have e : P212.pull (P212.conf (jordan_aut (dilAut hρ))) (pullAdd dWin toHalf (fun _ => 0) k) =
      pullAdd dWin toHalf (fun _ => 0) (dil ρ k) := by
    rw [pull_eq, dil, N4_6FieldCompose.pullAdd_comp toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
        cA.diff cA.inj cA.maps continuousOn_const,
      N4_6FieldCompose.pullAdd_comp cd.diff cd.inj cd.maps continuousOn_const
        toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const]
    exact PullAddCongr.pullAdd_congr (V := dWin) (fun z hz => toHalf_dil hρ hz) _ _
  rw [e] at hk
  obtain ⟨j, h2, h3, h4⟩ := hk n hn
  refine ⟨j, h2, ?_, ?_⟩
  · show toHalf '' points (cell dWin (loopLayer k) n) = _ '' (toHalf '' points (cell dWin (loopLayer (dil ρ k)) j))
    have h5 : points (cell dWin (loopLayer k) n) = autMap (dilAut hρ) '' points (cell dWin (loopLayer (dil ρ k)) j) := h3
    rw [h5, image_image, image_image]
    refine image_congr fun z hz => toHalf_dil hρ ?_
    exact cell_sub hz
  · have h5 : (loopLayer k).label n = (loopLayer (dil ρ k)).label j := h4
    unfold S44.turn; rw [h5]

/-- **For each factor, almost surely**: the exploration of the dilated field is the exploration of the field, scaled. -/
theorem ae_scaled (h1 : U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂zeroLaw, ∃ ψ, S44.crit (dil ρ h) = shrunkGeo (ρ ^ 2).toNNReal ψ (dil ρ h) (S44.crit h) ∧
      S44.IsTour h (S44.crit h) := by
  have hr := inv_pos.2 hρ
  have hc := (S44.crit_spec he).2.2
  filter_upwards [ae_line hρ, ae_loops h1 hρ, ae_dil hρ (ae_loops h1 hr), ht.2.2.2, hc, ae_dil hρ hc, ae_dil hρ hu]
    with h k1 k2 k3 k4 k5 k6 k7
  have hq : Real.sqrt ((ρ ^ 2).toNNReal : ℝ) = ρ := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hρ.le]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨ψ, hψ⟩ := trunk_time hρ k4.1.1 k1
  have hs : ∀ z, shr (ρ ^ 2).toNNReal z = z / ρ := fun z => by unfold shr; rw [hq]
  rw [dil_dil hρ hr, mul_inv_cancel₀ hρ.ne', dil_one] at k3
  have S : Shrunk (ρ ^ 2).toNNReal h (dil ρ h) ψ := by
    refine ⟨Real.toNNReal_pos.2 (pow_pos hρ 2), fun u => by rw [hψ, hs], fun j hj => ?_, fun n hn => ?_⟩
    · obtain ⟨n, a, b, c⟩ := k3 j hj
      refine ⟨n, a, ?_, c⟩
      rw [b]; refine image_congr fun z _ => ?_
      rw [hs, Complex.ofReal_inv, ← div_eq_inv_mul]
    · obtain ⟨j, a, b, c⟩ := k2 n hn
      refine ⟨j, a, ?_, c.symm⟩
      rw [b, image_image]
      refine (Eq.trans (image_congr fun z _ => ?_) (image_id _)).symm
      rw [hs, mul_div_cancel_left₀ _ hρ']; rfl
  exact ⟨ψ, k7 _ _ k6 (tour_scaled S k5), k5⟩

/-- **Almost every field is good.** -/
theorem ae_allScale (h1 : U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) :
    ∀ᵐ h ∂zeroLaw, AllScale h := by
  have k : ∀ᵐ v : ℝ, ∀ᵐ h ∂zeroLaw, Rel (sq v) (crit h) (crit (dil (Real.exp v) h)) := ae_of_all _ fun v => by
    filter_upwards [ae_scaled h1 ht he hu (Real.exp_pos v)] with h ⟨ψ, e, hI⟩
    rw [e]; exact rel_shr (sq_pos v) hI
  have k2 := (Measure.ae_ae_comm measurableSet_rel).1 k
  exact k2.mono fun h hh => hh.mono fun v hv => hv.similar (sq_pos v) (S44.steady_crit _) (S44.steady_crit _)

theorem ae_goodField (h1 : U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) :
    ∀ᵐ h ∂zeroLaw, GoodField h := by
  filter_upwards [ae_allScale h1 ht he hu, (S44.crit_spec he).2.2, ht.2.2.2] with h a b c
  exact ⟨a, tour_fine b c.2.2.2.2.1, tour_proper b⟩

/-- **The good quadruples** contain a measurable set which every pair of fixed marks fills. -/
theorem exists_goodQuad (h1 : U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport) :
    ∃ R : Set Quad, MeasurableSet R ∧ (∀ b x y, GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) ∧
      ∀ b x y J, GoodMarks x y → (b, x, y, J) ∈ R → GoodField (chordField b x y J) := by
  have h0 := ae_goodField h1 ht he hu
  let N := toMeasurable zeroLaw {h | ¬ GoodField h}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : zeroLaw N = 0 := by rw [measure_toMeasurable]; exact h0
  let S : Set Quad := {p | GoodMarks p.2.1 p.2.2.1}
  have hS : MeasurableSet S :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst) : Measurable fun p : Quad => (p.1, p.2.1, p.2.2.1))
      measurableSet_marks
  let r : S → Fld dWin × MarkSp := fun p => (p.1.2.2.2, ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.snd.snd.prodMk (Measurable.subtype_mk
    (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.fst.prodMk measurable_subtype_coe.snd.snd.fst)))
  let B : Set S := (fun p : S => chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) ⁻¹' N
  have hB : MeasurableSet B := (measurable_chordFam.comp hr) hN
  refine ⟨(Subtype.val '' B)ᶜ, (hS.subtype_image hB).compl, fun b x y hg => ?_, fun b x y J hg hR => ?_⟩
  · have h3 : ∀ᵐ h ∂zeroLaw, h ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    obtain ⟨m, e⟩ := hq.2.1 b x y hg
    have e' : Measure.map (chordField b x y) (S44.levelLaw b) = zeroLaw := e
    rw [← e'] at h3
    refine (ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_
    rintro ⟨p, hp, e2⟩
    refine hJ ?_
    have h4 : chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∈ N := hp
    rw [e2] at h4; exact h4
  · by_contra hn
    exact hR ⟨⟨(b, x, y, J), hg⟩, subset_toMeasurable _ _ hn, rfl⟩

end CriticalFK.P475
