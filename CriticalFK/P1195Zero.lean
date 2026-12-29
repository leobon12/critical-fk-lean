import CriticalFK.P1195Stage

/-! P1195: **a zero-one argument.** If the cells which one stage of the
exploration completes are good, and the point `w` is in such a cell with positive
probability, then all cells of the two-valued layer are good: in the cell of `w`
which is not completed the same experiment is run again. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1195
open S10 P201 MoT.S05M2 IGBlueprint.Lib.N36_3 S44
open P465 (L2 bk Dom dom_disk bk_law bk_meas two_rev cell_dom)

/-- **Loops of one stage**: a revealed layer with labels `c` and `c ± 2λ`; its cells with
other labels than `c` are good cells of the two-valued layer, and the point `w` is in one
of them with positive probability. -/
def LoopsAt (c : ℝ) : Prop := ∃ w ∈ points dWin, ∃ A : Fld dWin → Layer,
  IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A ∧
  levelLaw c {J | ¬ ∃ n, CellIndex dWin (A J) n ∧ w ∈ points (cell dWin (A J) n) ∧
    (A J).label n ≠ c} < 1 ∧
  ∀ᵐ J ∂levelLaw c, ∀ n, CellIndex dWin (A J) n → (A J).label n ≠ c →
    closure (points (cell dWin (A J) n)) ⊆ points dWin ∧
    Flat (layerMean dWin (L2 c dWin J)) (points (cell dWin (A J) n)) c

theorem stage_le {U : Window} (hU : Bornology.IsBounded (points U)) {P : Measure (Fld U)}
    [IsProbabilityMeasure P] {S : Set ℝ} {A : Fld U → Layer} (hA : IsRev U P S A) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) {Q : Set (Layer × Fld U)} (hQ : MeasurableSet Q)
    {C : Set Layer} (hC : MeasurableSet C) {m : ℝ≥0∞}
    (H : ∀ a ∈ C, Reg U a → (∀ n, idx (off U a) n → a.label n ∈ S) →
      ∀ κ : Measure (Fld U), IsProbabilityMeasure κ →
        Chars κ (fun z => clip B (layerMean U a z)) (off U a) → κ {T | (a, T) ∈ Q} ≤ m) :
    P {J | A J ∈ C ∧ (A J, J) ∈ Q} ≤ m * P (A ⁻¹' C) := by
  have := P223.layer_standardBorel
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU (P := P) (h := fun J => J) (r := A) measurable_id
    hA.meas (presc_layer (B := B) hU hB) (hA.idt hB hS)
  have hPm : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 inferInstance
  have mj : Measurable fun J => (A J, J) := hA.meas.prodMk measurable_id
  have hR : MeasurableSet ((C ×ˢ univ) ∩ Q : Set (Layer × Fld U)) := (hC.prod .univ).inter hQ
  have e : {J | A J ∈ C ∧ (A J, J) ∈ Q} = (fun J => (A J, J)) ⁻¹' ((C ×ˢ univ) ∩ Q) := by
    ext J; simp
  rw [e, ← Measure.map_apply mj hR, hj, Measure.compProd_apply hR]
  calc ∫⁻ a, K a (Prod.mk a ⁻¹' ((C ×ˢ univ) ∩ Q)) ∂P.map A
      ≤ ∫⁻ a, C.indicator (fun _ => m) a ∂P.map A := by
        refine lintegral_mono_ae ?_
        filter_upwards [hch, push_ae (p := fun a => Reg U a) hA.meas hA.reg, push_ae (p := fun a => ∀ n, idx (off U a) n → a.label n ∈ S) hA.meas hA.lab] with a e1 e2 e3
        by_cases ha : a ∈ C
        · rw [indicator_of_mem ha]
          refine (measure_mono fun T hT => ?_).trans (H a ha e2 e3 (K a) inferInstance e1)
          exact hT.2
        · rw [indicator_of_notMem ha]
          refine le_of_eq (measure_mono_null (fun T hT => ?_) measure_empty)
          exact absurd hT.1.1 ha
    _ = m * P (A ⁻¹' C) := by
        rw [lintegral_indicator_const hC, Measure.map_apply hA.meas hC]

theorem fixChart_cont {w : ℂ} (hw : ‖w‖ < 1) (V : Window) :
    ContinuousOn (fixChart w V) (points dWin) := by
  have h2 := mob_conf hw
  rw [P205.points_dWin] at h2 ⊢
  by_cases h : Disky V w
  · exact (rmap_isNorm h).1.1.continuousOn.comp h2.1.continuousOn h2.2.mapsTo
  · have e : fixChart w V = fun _ => 0 := by
      funext z; show MoT.S05M2.rmap V w _ = 0; unfold MoT.S05M2.rmap; rw [ite_eq_right h]; rfl
    rw [e]; exact continuousOn_const

/-- Layers with the same closed set and the same labels have the same cells and means. -/
theorem same_layer {U : Window} {A B : Layer} (h1 : A.trace = B.trace)
    (h2 : ∀ n, idx (off U B) n → A.label n = B.label n) :
    off U A = off U B ∧ ∀ z, layerMean U A z = layerMean U B z := by
  have e : off U A = off U B := by
    ext x; show x ∈ points U ∧ x ∉ A.trace ↔ x ∈ points U ∧ x ∉ B.trace; rw [h1]
  refine ⟨e, fun z => ?_⟩
  rw [layerMean_eq, layerMean_eq, e]
  split_ifs with hm
  · exact h2 _ (ix_spec hm).1
  · rfl

/-- What the canonical reading says about the cells of the two-valued layer. -/
theorem can_cell {c : ℝ} {J : Fld dWin} {n : ℕ} (hn : CellIndex dWin (can c J) n) :
    ∃ i, CellIndex dWin (L2 c dWin J) i ∧
      points (cell dWin (L2 c dWin J) i) = points (cell dWin (can c J) n) := by
  obtain ⟨i, h1, h2⟩ := cell_pl' (V := dWin) (χ := id) id_conf hn
  exact ⟨i, h1, by rw [h2, image_id]; rfl⟩

theorem can_mean {c : ℝ} {J : Fld dWin} {z : ℂ} (hz : z ∈ points dWin) :
    layerMean dWin (can c J) z = layerMean dWin (L2 c dWin J) z := mean_pl id_conf hz

theorem Flat.on_disk {g g' : ℂ → ℝ} {W : Set ℂ} {b : ℝ} (hW : closure W ⊆ points dWin)
    (hg : ∀ z ∈ points dWin, g' z = g z) (h : Flat g W b) : Flat g' W b :=
  Flat.congr dWin.isOpen hW hg h

section
variable {c : ℝ} {w : ℂ} {A : Fld dWin → Layer}

/-- The layer in the cell `i`, read in the chart which fixes `w`. -/
def rd (c : ℝ) (w : ℂ) (i : ℕ) (q : Layer × Fld dWin) : Layer :=
  pl (cel (off dWin q.1) i) (fixChart w (cel (off dWin q.1) i))
    (FF dWin {c} (HH (2 * heightGap) (2 * heightGap)) i q.1 q.2)

theorem rd_meas (h1 : TV) (hw : ‖w‖ < 1) (i : ℕ) : Measurable (rd c w i) := by
  have hm : Measurable fun q : Layer × Fld dWin => cel (off dWin q.1) i :=
    ((meas_cel i).comp meas_offU).comp measurable_fst
  exact meas_pl hm (fun z _ => (fixChart_meas w z).comp hm) (fun q => fixChart_cont hw _)
    (meas_FF (measurableSet_singleton c) (P465.fil h1) i)

/-- The point `w` is in the cell `i`, which has the label `c`. -/
def Here (c : ℝ) (w : ℂ) (i : ℕ) : Set Layer :=
  {a | w ∈ cel (off dWin a) i ∧ SelAt dWin {c} a i}

theorem here_meas (i : ℕ) : MeasurableSet (Here c w i) :=
  (((meas_cel i).comp meas_offU) (meas_mem w)).inter (meas_selAt (measurableSet_singleton c) i)

/-- Given the stage, the layer in the cell has the law of the whole layer. -/
theorem fibre_rd (h1 : TV) (hw : ‖w‖ < 1) {E : Set Layer} (hE : MeasurableSet E) {i : ℕ}
    {a : Layer} (ha : a ∈ Here c w i) (hr : Reg dWin a) {B : ℝ} (hB : |c| ≤ B)
    {κ : Measure (Fld dWin)} [IsProbabilityMeasure κ]
    (hκ : Chars κ (fun z => clip B (layerMean dWin a z)) (off dWin a)) :
    κ {T | rd c w i (a, T) ∈ E} = (levelLaw c).map (can c) E := by
  set V := cel (off dWin a) i with hV
  have hD : Dom V := cell_dom hr ha.2.1
  have hl : a.label i = c := ha.2.2
  have hχ := fixChart_conf hw hD ha.1
  have h2 := fibre_cell P465.bd hκ (n := i) (by rw [hl]; exact hB) hV
  rw [hl] at h2
  have m1 : Measurable fun k : Fld V => pl V (fixChart w V) (L2 c V k) :=
    meas_pl measurable_const (fun _ _ => measurable_const) (fun _ => hχ.1.continuousOn)
      (two_rev h1 hD c).meas
  have e1 : {T | rd c w i (a, T) ∈ E} =
      restrictField V ⁻¹' ((fun k => pl V (fixChart w V) (L2 c V k)) ⁻¹' E) := by
    ext T
    show pl V (fixChart w V) (FF _ _ _ _ _ _) ∈ E ↔ pl V (fixChart w V) (L2 c V _) ∈ E
    rw [FF, ite_eq_left ha.2, hl]; rfl
  have hVD : V ≤ dWin := (cel_le _ _).trans (off_le _ _)
  rw [e1, ← Measure.map_apply (Lib.N2_3R.measurable_restrictField hVD) (m1 hE), h2]
  have h3 := pl_two h1 hD.2 hD.dir (dom_conn hD) hχ c
  have h4 := bk_law hχ hD.2 c
  rw [show (levelLaw c) = gffLaw dWin fun _ => c from rfl, ← h4,
    Measure.map_map (can_meas h1 c) (bk_meas hχ), Measure.map_apply ((can_meas h1 c).comp (bk_meas hχ)) hE]
  refine measure_congr ?_
  filter_upwards [h3] with k hk
  exact propext (by show pl _ _ _ ∈ E ↔ can c _ ∈ E; rw [hk]; rfl)

/-- A bad cell around `w` is a bad cell around `w` in the chart of an open cell. -/
theorem bad_step (h1 : TV) (hw : w ∈ points dWin)
    (hA : IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A)
    (hL : ∀ᵐ J ∂levelLaw c, ∀ n, CellIndex dWin (A J) n → (A J).label n ≠ c →
      closure (points (cell dWin (A J) n)) ⊆ points dWin ∧
      Flat (layerMean dWin (L2 c dWin J)) (points (cell dWin (A J) n)) c) :
    ∀ᵐ J ∂levelLaw c, BadAt c w (can c J) → ∃ i, A J ∈ Here c w i ∧ BadAt c w (rd c w i (A J, J)) := by
  have hg := gap_pos
  have hwn : ‖w‖ < 1 := by rw [P205.points_dWin] at hw; exact mem_ball_zero_iff.1 hw
  have hP : IsProbabilityMeasure (levelLaw c) := gff_prob P465.bd c
  have hSb : ∀ s ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    rintro s (rfl | rfl | rfl)
    · linarith
    · exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
    · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
  filter_upwards [hL, hA.reg, P465.stage_fill h1 hA,
    ae_cellGood (B := |c| + 2 * heightGap) (α := 2 * heightGap) (β := 2 * heightGap)
      (H := HH (2 * heightGap) (2 * heightGap)) P465.bd (by positivity) hSb
      (Set.toFinite _).measurableSet (measurableSet_singleton c) (P465.fil h1) hA] with J a1 a2 a3 a4 hbad
  set x : Rec := recA dWin {c} (HH (2 * heightGap) (2 * heightGap)) A J with hx
  have hG : GR dWin {c} x := ⟨a2, fun n hn hs => (a4 n ⟨hn, hs⟩).1⟩
  obtain ⟨e1, e2⟩ := same_layer (U := dWin) (A := fillL dWin {c} x) (B := L2 c dWin J) a3.1 a3.2
  obtain ⟨n, hn, hwn', hb⟩ := hbad
  obtain ⟨i₀, hi₀, hW⟩ := can_cell hn
  have hwL : w ∈ points (cell dWin (L2 c dWin J) i₀) := by rw [hW]; exact hwn'
  rw [mem_cell, ← e1, mem_cel] at hwL
  have hwA : w ∈ off dWin (A J) := fill_off_le (x := x) hwL.1
  set i := ix (off dWin (A J)) w with hi
  have hiI : idx (off dWin x.1) i := (ix_spec hwA).1
  have hwi : w ∈ cel (off dWin x.1) i := mem_cel_ix hwA
  have hcell (k : ℕ) (hk : CellIndex dWin (fillL dWin {c} x) k)
      (hwk : w ∈ points (cell dWin (fillL dWin {c} x) k)) :
      points (cell dWin (can c J) n) = points (cell dWin (fillL dWin {c} x) k) := by
    rw [mem_cell, mem_cel] at hwk
    rw [← hW, cell_eq, cell_eq, ← e1, ← hwL.2.1, hwk.2.1]
  by_cases hl : (A J).label i = c
  · refine ⟨i, ⟨hwi, hiI, hl⟩, by_contra fun hgood => hb ?_⟩
    set V := cel (off dWin x.1) i with hV
    have hD : Dom V := cell_dom a2 hiI
    have hχ := fixChart_conf hwn hD hwi
    have hrd : rd c w i (A J, J) = pl V (fixChart w V) (x.2 i) := rfl
    have hwV : w ∈ off V (x.2 i) := (mem_filled hG hl hwi).1 hwL.1
    obtain ⟨f1, f2, -⟩ := filled_cell hG hiI hl (i := ix (off V (x.2 i)) w) (ix_spec hwV).1
    have hwB : w ∈ points (cell V (x.2 i) (ix (off V (x.2 i)) w)) := by
      rw [mem_cell]; exact mem_cel_ix hwV
    obtain ⟨j, j1, j2⟩ := cell_pl hχ (B := x.2 i) (ix_spec hwV).1
    have hwj : w ∈ points (cell dWin (pl V (fixChart w V) (x.2 i)) j) := by
      rw [j2] at hwB
      obtain ⟨z, hz, he⟩ := hwB
      have hzD : z ∈ points dWin := by rw [mem_cell, mem_cel] at hz; exact hz.1.1
      have hzw : z = w := hχ.2.injOn hzD hw (he.trans (fixChart_self hD hwi).symm)
      rw [hzw] at hz
      exact hz
    have hok : CellOK c (pl V (fixChart w V) (x.2 i)) j := by_contra fun h =>
      hgood (by rw [hrd]; exact ⟨j, j1, hwj, h⟩)
    have hVD : (V : Set ℂ) ⊆ points dWin := (cel_le _ _).trans (off_le _ _)
    have h5 := push_ok hχ hok (g := layerMean dWin (can c J)) fun y hy => by
      rw [can_mean (hVD hy), ← e2]
      exact filled_mean hG hiI hl hy
    rw [← j2, ← f2, ← hcell _ f1 (by rw [f2]; exact hwB)] at h5
    exact ⟨h5.1.trans hVD, h5.2⟩
  · exfalso
    obtain ⟨f1, f2, -⟩ := kept_cell hG hiI (fun h => hl h)
    have h5 := a1 i hiI hl
    rw [show cell dWin (A J) i = cell dWin (fillL dWin {c} x) i from f2.symm,
      ← hcell i f1 (by rw [f2, mem_cell]; exact hwi)] at h5
    exact hb ⟨h5.1, h5.2.on_disk h5.1 fun z hz => can_mean hz⟩

end

/-- **Zero-one**, at one point. -/
theorem zero_at (h1 : TV) {c : ℝ} (hL : LoopsAt c) :
    ∃ w ∈ points dWin, ∀ᵐ J ∂levelLaw c, ¬ BadAt c w (can c J) := by
  obtain ⟨w, hw, A, hA, hq, hG⟩ := hL
  refine ⟨w, hw, ?_⟩
  have hg := gap_pos
  have hwn : ‖w‖ < 1 := by rw [P205.points_dWin] at hw; exact mem_ball_zero_iff.1 hw
  have hP : IsProbabilityMeasure (levelLaw c) := gff_prob P465.bd c
  have := P223.layer_standardBorel
  have : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have hSb : ∀ s ∈ ({c, c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    rintro s (rfl | rfl | rfl)
    · linarith
    · exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
    · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
  have mC := can_meas h1 c
  set Λ := (levelLaw c).map (can c) with hΛ
  have hPΛ : IsProbabilityMeasure Λ := (Measure.isProbabilityMeasure_map_iff mC.aemeasurable).2 hP
  set Bad : Set Layer := {P | BadAt c w P} with hBad
  set E := toMeasurable Λ Bad with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hcover : ∀ᵐ J ∂levelLaw c, J ∈ can c ⁻¹' Bad →
      J ∈ ⋃ i, {J | A J ∈ Here c w i ∧ (A J, J) ∈ rd c w i ⁻¹' E} := by
    filter_upwards [bad_step h1 hw hA hG] with J hJ hb
    obtain ⟨i, h2, h3⟩ := hJ hb
    exact mem_iUnion.2 ⟨i, h2, subset_toMeasurable _ _ h3⟩
  have hterm (i : ℕ) : levelLaw c {J | A J ∈ Here c w i ∧ (A J, J) ∈ rd c w i ⁻¹' E} ≤
      Λ Bad * levelLaw c (A ⁻¹' Here c w i) := by
    refine stage_le P465.bd hA (B := |c| + 2 * heightGap) (by positivity) hSb (rd_meas h1 hwn i hEm)
      (here_meas i) fun a ha hr _ κ _ hκ => ?_
    rw [← measure_toMeasurable (μ := Λ) Bad]
    exact (fibre_rd h1 hwn hEm ha hr (by linarith) hκ).le
  have hdis : Pairwise (Function.onFun Disjoint fun i => A ⁻¹' Here c w i) := by
    intro i j hij
    rw [Function.onFun, disjoint_left]
    intro J h2 h3
    exact hij ((mem_cel.1 h2.1).2.1.symm.trans (mem_cel.1 h3.1).2.1)
  have hsum : ∑' i, levelLaw c (A ⁻¹' Here c w i) ≤ levelLaw c {J | ¬ ∃ n, CellIndex dWin (A J) n ∧
      w ∈ points (cell dWin (A J) n) ∧ (A J).label n ≠ c} := by
    rw [← measure_iUnion hdis fun i => hA.meas (here_meas i)]
    refine measure_mono fun J hJ => ?_
    obtain ⟨i, h2, h3⟩ := mem_iUnion.1 hJ
    rintro ⟨n, -, h5, h6⟩
    rw [mem_cell] at h5
    rw [← (mem_cel.1 h5).2.1, (mem_cel.1 h2).2.1] at h6
    exact h6 h3.2
  set q := levelLaw c {J | ¬ ∃ n, CellIndex dWin (A J) n ∧
      w ∈ points (cell dWin (A J) n) ∧ (A J).label n ≠ c} with hqd
  have hle : levelLaw c (can c ⁻¹' Bad) ≤ Λ Bad * q := by
    refine (measure_mono_ae hcover).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _
  have hp : Λ Bad ≤ Λ Bad * q := (push_outer mC Bad).trans hle
  have h0 : Λ Bad = 0 := by
    by_contra hne
    have hfin : Λ Bad ≠ ∞ := measure_ne_top _ _
    have := ENNReal.mul_lt_mul_right hne hfin hq
    rw [mul_one] at this
    exact absurd hp (not_le.2 this)
  rw [h0, zero_mul] at hle
  exact le_antisymm ((measure_mono fun J hJ => not_not.1 hJ).trans hle) zero_le

/-- **All cells of the two-valued layer of the disk are good.** -/
theorem all_good (h1 : TV) {c : ℝ} (hL : LoopsAt c) : ∀ᵐ J ∂levelLaw c, GoodL c (can c J) := by
  obtain ⟨w, hw, h2⟩ := zero_at h1 hL
  have hwn : ‖w‖ < 1 := by rw [P205.points_dWin] at hw; exact mem_ball_zero_iff.1 hw
  have key (r : ℕ) : ∀ᵐ J ∂levelLaw c, CellIndex dWin (can c J) r → CellOK c (can c J) r := by
    by_cases hr : rationalPoint r ∈ points dWin
    · have hrn : ‖-rationalPoint r‖ < 1 := by
        rw [norm_neg]; rw [P205.points_dWin] at hr; exact mem_ball_zero_iff.1 hr
      let χ : ℂ → ℂ := diskMob (-rationalPoint r) ∘ diskMob w
      have hχ : IsConformalBijection χ (points dWin) (points dWin) :=
        ⟨(mob_conf hrn).1.comp (mob_conf hwn).1 (mob_conf hwn).2.mapsTo,
          (mob_conf hrn).2.comp (mob_conf hwn).2⟩
      have hχw : χ w = rationalPoint r := by
        show diskMob _ (diskMob w w) = _
        rw [mob_self]; simp [diskMob]
      have h4 := bk_law hχ P465.bd c
      have h5 := h2
      rw [show (levelLaw c) = gffLaw dWin fun _ => c from rfl, ← h4] at h5
      filter_upwards [ae_of_ae_map (bk_meas hχ).aemeasurable h5,
        pl_two h1 P465.bd dom_disk.dir (dom_conn dom_disk) hχ c] with J b1 b2 hJ
      have b3 : ¬ BadAt c w (pl dWin χ (L2 c dWin J)) := by rw [b2]; exact b1
      obtain ⟨i₀, hi₀, hW⟩ := can_cell hJ
      have hrc : rationalPoint r ∈ points (cell dWin (can c J) r) := by
        rw [mem_cell, cel_idx (show idx (off dWin (can c J)) r from hJ)]; exact self_cmp hJ.1
      obtain ⟨j, j1, j2⟩ := cell_pl hχ hi₀
      have hwj : w ∈ points (cell dWin (pl dWin χ (L2 c dWin J)) j) := by
        rw [← hW, j2] at hrc
        obtain ⟨z, hz, he⟩ := hrc
        have hzD : z ∈ points dWin := by rw [mem_cell, mem_cel] at hz; exact hz.1.1
        rwa [← hχ.2.injOn hzD hw (he.trans hχw.symm)]
      have hok : CellOK c (pl dWin χ (L2 c dWin J)) j := by_contra fun h => b3 ⟨j, j1, hwj, h⟩
      have h6 := push_ok hχ hok (g := layerMean dWin (can c J)) fun y hy => can_mean hy
      rw [← j2, hW] at h6
      exact h6
    · exact ae_of_all _ fun J hJ => absurd hJ.1.1 hr
  filter_upwards [ae_all_iff.2 key] with J hJ n hn
  exact hJ n hn

end CriticalFK.P1195
