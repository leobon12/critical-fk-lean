import CriticalFK.P357Shrink
import CriticalFK.P209SideId

/-! The lift at a wall is the limit of the means of its nested layers, along a sequence which depends only
on the test and on the class of the wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

/-- From the walls of the field to the coupling. -/
theorem cam_of_walls (hb : U6_1b) (hh : U6_1h) (p : Bool) {R : AuxiliaryField → Wall → Prop}
    (hR : ∀ J W V, SameWall W V → (R J W ↔ R J V))
    (h : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → R J W) : ∀ᵐ x ∂cam p, R x.1.1 x.2 := by
  have h1 := (P208.ae_loopIntensity_iff hb hh p (fun x => R x.1 x.2) hR).2 h
  rw [(hb p).2.2.2.1.2] at h1
  exact ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable h1

/-- The disk of a given size. -/
def bN (N : ℕ) : Window := ⟨ball 0 N, isOpen_ball⟩

theorem bN_bdd (N : ℕ) : Bornology.IsBounded (points (bN N)) := isBounded_ball

/-- The class of a wall: the side `t` is in a disk and contains the support of the test. -/
def Cls (F : Set Wall) (N : ℕ) (t : Side) (φ : PlaneTest) : Set Wall :=
  (canon ⁻¹' F ∩ {W | sw t W ≤ bN N}) ∩ ({W | tsupport (φ : ℂ → ℝ) ⊆ points (sw t W)} ∩ {W | pole ∉ W.loop.trace})

theorem meas_cls {F : Set Wall} (hF : MeasurableSet F) (N : ℕ) (t : Side) (φ : PlaneTest) :
    MeasurableSet (Cls F N t φ) :=
  ((measurable_canon hF).inter ((measurable_sw t) (Lib.N25_1.measurableSet_le_window _))).inter
    ((measurableSet_sub_sw t φ.hasCompactSupport.isCompact).inter (measurableSet_trace pole).compl)

theorem jordan_of {W : Wall} (hW : W.Valid) {t : Side}
    (hB : Bornology.IsBounded (points (sideWindow W t))) : pole ∉ W.side t := fun h => by
  obtain ⟨m, hm⟩ := exists_far (side_open hW t) h
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  rw [points_sideWindow hW] at hR
  have h1 : ((max (m : ℝ) (|R| + 1) : ℝ) : ℂ) ∈ {w : ℂ | (m : ℝ) ≤ ‖w‖} := by
    show (m : ℝ) ≤ ‖((max (m : ℝ) (|R| + 1) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_abs_self _)
  have h2 := mem_closedBall_zero_iff.1 (hR (hm h1))
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := (le_max_right (m : ℝ) (|R| + 1)).trans (le_abs_self _)
  linarith [le_abs_self R]

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool)
  (hn : ∀ᵐ J ∂auxiliaryLaw, Nice J ∧ More p J) {F : Set Wall} (hF : MeasurableSet F)
  (hfin : cam p (Prod.snd ⁻¹' (canon ⁻¹' F)) < ∞) (N : ℕ) (t : Side) (φ : PlaneTest)

/-- The point of the nested layers. -/
def pq (t : Side) (x : Wall × PlaneField) : Window × ℝ × PlaneField := (sw t x.1, x.1.datum t, x.2)

theorem meas_pq (t : Side) : Measurable (pq t) :=
  ((measurable_sw t).comp measurable_fst).prodMk (((measurable_datum t).comp measurable_fst).prodMk measurable_snd)

/-- The squared distance to the mean. -/
def sqd (t : Side) (φ : PlaneTest) (n : ℕ) (x : Wall × PlaneField) : ℝ≥0∞ :=
  ENNReal.ofReal ((x.2 φ - mp n φ (pq t x)) ^ 2)

include ha in
theorem meas_sqd (n : ℕ) : Measurable (sqd t φ n) :=
  ((((measurable_distOn_apply φ).comp measurable_snd).sub
    ((meas_mp ⟨ha.1, ha.2.1⟩ n φ).comp (meas_pq t))).pow_const 2).ennreal_ofReal

include ha hb hF hfin in
/-- The mean square distance is the mean of the variance left. -/
theorem sq_eq (n : ℕ) : ∫⁻ x, sqd t φ n x ∂jl p (Cls F N t φ) =
    ∫⁻ x, ENNReal.ofReal (vp n φ (pq t x)) ∂jl p (Cls F N t φ) := by
  have hE := meas_cls hF N t φ
  have hfE : cam p (Prod.snd ⁻¹' Cls F N t φ) < ∞ :=
    (measure_mono (preimage_mono fun W hW => hW.1.1)).trans_lt hfin
  have := jl_finite hfE
  have hTV : P201.TV := ⟨ha.1, ha.2.1⟩
  have mv : Measurable fun x : Wall × PlaneField => ENNReal.ofReal (vp n φ (pq t x)) :=
    ((meas_vp hTV n φ).comp (meas_pq t)).ennreal_ofReal
  rw [← lk_joint p (Cls F N t φ), Measure.lintegral_compProd (meas_sqd ha t φ n), Measure.lintegral_compProd mv]
  refine lintegral_congr_ae ?_
  have hin : ∀ᵐ W ∂(jl p (Cls F N t φ)).fst, W ∈ Cls F N t φ := by
    rw [jl_fst hb p]
    exact (ae_map_iff measurable_snd.aemeasurable hE).2 (ae_restrict_mem (measurable_snd hE))
  filter_upwards [hin, side_law hb p hE hfE t] with W hW hl
  obtain ⟨⟨-, hWN⟩, hWs, hWp⟩ := hW
  have hWN' : sw t W ≤ bN N := hWN
  have hWs' : tsupport (φ : ℂ → ℝ) ⊆ points (sw t W) := hWs
  rw [sw_eq hl.1] at hWN' hWs'
  set U := sideWindow W t with hU
  have hB : Bornology.IsBounded (points U) := (bN_bdd N).subset hWN'
  have hJ : IsJordanWindow U := P220.disk_jordan hl.1 hWp (jordan_of hl.1 hB)
  have hP := P201.gff_prob hB (W.datum t)
  let ψ : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hWs'⟩
  have hR := rev_lv hTV hJ (W.datum t) n
  have mr : Measurable (restrictField U : PlaneField → Fld U) := Lib.N2_3R.measurable_restrictField le_top
  have eφ : ∀ k : PlaneField, restrictField U k ψ = k φ := fun k => by
    rw [Lib.N2_3R.restrictField_apply le_top]
    have : asTest ⊤ (φ : ℂ → ℝ) = φ := asTest_top φ
    exact congrArg k this
  have m1 : Measurable fun h : Fld U => ENNReal.ofReal
      ((h ψ - ∫ z, layerMean U (lv U (W.datum t) n h) z * ψ z) ^ 2) := by
    have a := (P201.meas_int (f := fun q : Layer × ℂ => layerMean U q.1 q.2)
      (P201.meas_lm measurable_const measurable_fst measurable_snd) ψ).comp hR.meas
    exact (((measurable_distOn_apply ψ).sub a).pow_const 2).ennreal_ofReal
  have m2 : Measurable fun h : Fld U => ENNReal.ofReal
      (P201.gv (P201.off U (lv U (W.datum t) n h) : Set ℂ) ψ) :=
    ((P201.presc_layer (B := 0) hB le_rfl).mg ψ).ennreal_ofReal.comp hR.meas
  have h1 := rev_sq hB (sl_fin _ n) hR ψ
  rw [← hl.2, lintegral_map m1 mr, lintegral_map m2 mr] at h1
  have e1 : ∀ k, sqd t φ n (W, k) = ENNReal.ofReal ((restrictField U k ψ -
      ∫ z, layerMean U (lv U (W.datum t) n (restrictField U k)) z * ψ z) ^ 2) := fun k => by
    rw [eφ]
    show ENNReal.ofReal ((k φ - mp n φ (sw t W, W.datum t, k)) ^ 2) = _
    rw [sw_eq hl.1]; rfl
  have e2 : ∀ k, ENNReal.ofReal (vp n φ (pq t (W, k))) =
      ENNReal.ofReal (P201.gv (P201.off U (lv U (W.datum t) n (restrictField U k)) : Set ℂ) ψ) := fun k => by
    show ENNReal.ofReal (vp n φ (sw t W, W.datum t, k)) = _
    rw [sw_eq hl.1]; rfl
  simp only [e1, e2]
  exact h1

include ha hb hh hn hF hfin in
theorem sq_lim : Tendsto (fun n => ∫⁻ x, sqd t φ n x ∂jl p (Cls F N t φ)) atTop (𝓝 0) := by
  have hE := meas_cls hF N t φ
  have hfE : cam p (Prod.snd ⁻¹' Cls F N t φ) < ∞ :=
    (measure_mono (preimage_mono fun W hW => hW.1.1)).trans_lt hfin
  have hTV : P201.TV := ⟨ha.1, ha.2.1⟩
  have hfr : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' Cls F N t φ)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  simp only [sq_eq ha hb p hF hfin N t φ]
  have mv : ∀ n, Measurable fun x : Wall × PlaneField => ENNReal.ofReal (vp n φ (pq t x)) := fun n =>
    ((meas_vp hTV n φ).comp (meas_pq t)).ennreal_ofReal
  have ej : ∀ n, ∫⁻ x, ENNReal.ofReal (vp n φ (pq t x)) ∂jl p (Cls F N t φ) =
      ∫⁻ x in Prod.snd ⁻¹' Cls F N t φ, ENNReal.ofReal (vp n φ (pq t (x.2, liftAtWall x.1.1 x.2))) ∂cam p := fun n =>
    lintegral_map' (mv n).aemeasurable (aem_pair hb p).restrict
  simp only [ej]
  -- the pointwise limit
  have hpt : ∀ᵐ x ∂cam p, pole ∉ x.2.side t → tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow x.2 t) →
      Tendsto (fun n => vp n φ (sideWindow x.2 t, x.2.datum t, liftAtWall x.1.1 x.2)) atTop (𝓝 0) := by
    refine cam_of_walls hb hh p (R := fun J W => pole ∉ W.side t → tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) →
      Tendsto (fun n => vp n φ (sideWindow W t, W.datum t, liftAtWall J W)) atTop (𝓝 0)) (fun J W V h => by
        unfold sideWindow; rw [P208.sameWall_side h, P208.sameWall_datum h, P208.sameWall_liftAtWall h]) ?_
    filter_upwards [hn] with J hJ W hW hs hsub
    exact var_zero hJ.1 hJ.2 hW hs ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub⟩
  have hv : ∀ᵐ x ∂cam p, x.2.Valid := (ae_valid hb p).mono fun _ h => h.1
  have hin : ∀ᵐ x ∂(cam p).restrict (Prod.snd ⁻¹' Cls F N t φ), x.2 ∈ Cls F N t φ := ae_restrict_mem (measurable_snd hE)
  by_cases hsN : tsupport (φ : ℂ → ℝ) ⊆ points (bN N)
  · let χ : Test (bN N) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsN⟩
    have h2 := tendsto_lintegral_of_dominated_convergence' (μ := (cam p).restrict (Prod.snd ⁻¹' Cls F N t φ))
      (F := fun n x => ENNReal.ofReal (vp n φ (pq t (x.2, liftAtWall x.1.1 x.2)))) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (P201.gv (bN N : Set ℂ) χ))
      (fun n => (mv n).comp_aemeasurable (aem_pair hb p).restrict) (fun n => ?_) ?_ ?_
    · rwa [lintegral_zero] at h2
    · filter_upwards [hin] with x hx
      have hx2 : sw t x.2 ≤ bN N := hx.1.2
      exact ENNReal.ofReal_le_ofReal (P201.gv_mono (bN_bdd N) ((P201.off_le _ _).trans hx2) le_rfl χ)
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [hin, ae_restrict_of_ae hpt, ae_restrict_of_ae hv] with x hx h3 hxv
      obtain ⟨⟨-, h4⟩, h5, h6⟩ := hx
      have h4' : sw t x.2 ≤ bN N := h4
      have h5' : tsupport (φ : ℂ → ℝ) ⊆ points (sw t x.2) := h5
      rw [sw_eq hxv] at h4' h5'
      have h7 := (ENNReal.continuous_ofReal.tendsto _).comp
        (h3 (jordan_of hxv ((bN_bdd N).subset h4')) h5')
      rw [ENNReal.ofReal_zero] at h7
      show Tendsto (fun n => ENNReal.ofReal (vp n φ (sw t x.2, _, _))) _ _
      rw [sw_eq hxv]; exact h7
  · have he : Prod.snd ⁻¹' Cls F N t φ = (∅ : Set PalmSample) := by
      refine eq_empty_of_forall_notMem fun x hx => hsN ?_
      have h5 : tsupport (φ : ℂ → ℝ) ⊆ points (sw t x.2) := hx.2.1
      have h4 : sw t x.2 ≤ bN N := hx.1.2
      exact h5.trans h4
    simp [he]

include ha hb hh hn hF hfin in
/-- **The lift is the limit of the means.** -/
theorem exists_seq : ∃ ns : ℕ → ℕ, ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → canon W ∈ F →
    sideWindow W t ≤ bN N → tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) →
      Tendsto (fun j => mp (ns j) φ (sideWindow W t, W.datum t, liftAtWall J W)) atTop (𝓝 (liftAtWall J W φ)) := by
  have hl := sq_lim ha hb hh p hn hF hfin N t φ
  have hch : ∀ j : ℕ, ∃ n, ∫⁻ x, sqd t φ n x ∂jl p (Cls F N t φ) ≤ (1 / 2 : ℝ≥0∞) ^ j := fun j =>
    (hl.eventually (ge_mem_nhds (by
      exact ENNReal.pow_pos (by simp) j))).exists
  choose ns hns using hch
  refine ⟨ns, ?_⟩
  have h1 : ∀ᵐ x ∂jl p (Cls F N t φ), ∑' j, sqd t φ (ns j) x < ∞ := by
    refine ae_lt_top (Measurable.tsum fun j => meas_sqd ha t φ (ns j)) ?_
    rw [lintegral_tsum fun j => (meas_sqd ha t φ (ns j)).aemeasurable]
    refine ((ENNReal.tsum_le_tsum hns).trans_lt ?_).ne
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))
  have h2 : ∀ᵐ x ∂cam p, x.2 ∈ Cls F N t φ →
      Tendsto (fun j => mp (ns j) φ (pq t (x.2, liftAtWall x.1.1 x.2))) atTop (𝓝 (liftAtWall x.1.1 x.2 φ)) := by
    have h3 := ae_of_ae_map (aem_pair hb p).restrict h1
    filter_upwards [(ae_restrict_iff' (measurable_snd (meas_cls hF N t φ))).1 h3] with x hx hxE
    have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hx hxE).ne
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
    have h6 : Tendsto (fun j => (liftAtWall x.1.1 x.2 φ - mp (ns j) φ (pq t (x.2, liftAtWall x.1.1 x.2))) ^ 2)
        atTop (𝓝 0) := by
      refine h5.congr fun j => ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have h7 : Tendsto (fun j => liftAtWall x.1.1 x.2 φ - mp (ns j) φ (pq t (x.2, liftAtWall x.1.1 x.2)))
        atTop (𝓝 0) := by
      have h8 := (Real.continuous_sqrt.tendsto _).comp h6
      rw [Real.sqrt_zero] at h8
      refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h8.congr fun j => ?_)
      exact Real.sqrt_sq_eq_abs _
    have h9 := (tendsto_const_nhds (x := liftAtWall x.1.1 x.2 φ)).sub h7
    rw [sub_zero] at h9
    exact h9.congr fun j => by ring
  refine ae_walls hb hh p (R := fun J W => canon W ∈ F → sideWindow W t ≤ bN N →
    tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) →
      Tendsto (fun j => mp (ns j) φ (sideWindow W t, W.datum t, liftAtWall J W)) atTop (𝓝 (liftAtWall J W φ)))
    (fun J W V h => by
      unfold sideWindow
      rw [P208.sameWall_side h, P208.sameWall_datum h, P208.sameWall_liftAtWall h, canon_eq h]) ?_
  filter_upwards [h2, ae_valid hb p, ae_no_pole ha hb p] with x hx hv hp a b c
  have h3 := hx ⟨⟨a, by show sw t x.2 ≤ _; rwa [sw_eq hv.1]⟩, by show _ ⊆ points (sw t x.2); rwa [sw_eq hv.1], hp⟩
  unfold pq at h3
  simp only [sw_eq hv.1] at h3
  exact h3
end

end CriticalFK.P357
