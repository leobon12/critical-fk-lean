import CriticalFK.P214Survive
import CriticalFK.P223Sides
import CriticalFK.P231Cells

/-! P1902: **every rational point leaves the live windows after finitely many steps**, also on the side which contains the pole. The survival
probabilities of `P214Survive` for all Dirichlet windows (there: bounded ones), and the passage to all sides of all walls. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1902
open S10 P214

variable {D : Window} {m : ℝ}

/-- Survival after the first layer, in the fibre of the layer. -/
theorem fibre_rest [IsProbabilityMeasure (joint D m)] (h1 : U6_1a) (hD : IsDirichletDomain D) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ points D) :
    ∀ᵐ x ∂joint D m, ∃ i, z ∈ points (cell D x.2 i) ∧ IsDirichletDomain (cell D x.2 i) ∧
      (x.2.label i = m * heightGap - heightGap ∨ x.2.label i = m * heightGap + heightGap) ∧
      P202.fibre D (joint D m) x.2 (Prod.mk x.2 ⁻¹' rest c D n z) =
        if Ok c (x.2.label i) then surv c n (cell D x.2 i) (x.2.label i / heightGap) z else 0 := by
  obtain ⟨hF, hP⟩ := half_map h1 hD m
  have hU := P202.admissible_of_dirichlet hD
  have h0 : ∀ᵐ x ∂joint D m, z ∉ x.2.trace :=
    measure_eq_zero_iff_ae_notMem.1 (trace_null hU (P202.ne_univ_of_dirichlet hD) hP hz)
  filter_upwards [h0, hP.2.2.1, P202.fibre_cell hU hP, P202.ae_bounded_trace hD hP] with x hx hv hf hb
  obtain ⟨i, hi⟩ := P202.exists_cell (V := D) (A := x.2) ⟨hz, hx⟩
  have hI := P202.index_of_mem hi
  refine ⟨i, hi, P202.dirichlet_cell hD hv.2.2.1 hb hI, hv.2.2.2 i hI, ?_⟩
  by_cases ho : Ok c (x.2.label i)
  · rw [ite_eq_left ho]
    have e : Prod.mk x.2 ⁻¹' rest c D n z = restrictField (cell D x.2 i) ⁻¹'
        {k : Fld (cell D x.2 i) | z ∈ act c (cell D x.2 i) (x.2.label i / heightGap) k n} := by
      ext h
      constructor
      · rintro ⟨j, -, -, hj⟩
        obtain rfl : j = i := P202.cell_unique (act_subset _ _ _ _ _ hj) hi
        exact hj
      · exact fun hh => ⟨i, hI, ho, hh⟩
    have hr : Measurable (restrictField (U := D) (cell D x.2 i)) :=
      Lib.N2_3R.measurable_restrictField (P202.cell_le' D x.2 i)
    rw [e, ← Measure.map_apply hr (measurableSet_surv (famMeas_of h1) c n _ _ z), hf i hI]
    unfold surv
    rw [div_mul_cancel₀ _ heightGap_pos.ne']
  · rw [ite_eq_right ho]
    have e : Prod.mk x.2 ⁻¹' rest c D n z = ∅ := by
      refine eq_empty_of_forall_notMem fun h => ?_
      rintro ⟨j, -, hoj, hj⟩
      obtain rfl : j = i := P202.cell_unique (act_subset _ _ _ _ _ hj) hi
      exact ho hoj
    rw [e, measure_empty]

/-- **One step.** -/
theorem surv_succ (h1 : U6_1a) (hD : IsDirichletDomain D) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ points D) {p q : ℝ≥0∞}
    (hp : ∀ E : Window, IsDirichletDomain E → z ∈ points E →
      (if Ok c ((m + 1) * heightGap) then surv c n E (m + 1) z else 0) = p)
    (hq : ∀ E : Window, IsDirichletDomain E → z ∈ points E →
      (if Ok c ((m - 1) * heightGap) then surv c n E (m - 1) z else 0) = q) :
    surv c (n + 1) D m z = (1 / 2) * p + (1 / 2) * q := by
  obtain ⟨hF, hP⟩ := half_map h1 hD m
  have hprob : IsProbabilityMeasure (joint D m) := hP.1
  have e : {h : Fld D | z ∈ act c D m h (n + 1)} = {h | (halfLayer D m h, h) ∈ rest c D n z} := by
    ext h; exact mem_act_succ c D m h n z
  obtain ⟨hA, hB⟩ := half_half heightGap_pos (P202.admissible_of_dirichlet hD) (P202.ne_univ_of_dirichlet hD) hP hz
  have hY : Measurable fun x : Fld D × Layer => layerMean D x.2 z := (measurable_mean_at D z).comp measurable_snd
  set A := {x : Fld D × Layer | layerMean D x.2 z = m * heightGap + heightGap}
  set B := {x : Fld D × Layer | layerMean D x.2 z = m * heightGap - heightGap}
  have hAm : MeasurableSet A := hY (measurableSet_singleton _)
  have hBm : MeasurableSet B := hY (measurableSet_singleton _)
  have h2 : ∀ᵐ x ∂joint D m, P202.fibre D (joint D m) x.2 (Prod.mk x.2 ⁻¹' rest c D n z) =
      A.indicator (fun _ => p) x + B.indicator (fun _ => q) x := by
    filter_upwards [fibre_rest h1 hD c n hz] with x ⟨i, hi, hE, hl, hf⟩
    have hy := P202.layerMean_of_mem hi
    rw [hf]
    rcases hl with hl | hl
    · have hxB : x ∈ B := hy.trans hl
      have hxA : x ∉ A := fun h => by
        have h3 : layerMean D x.2 z = m * heightGap + heightGap := h
        have h4 := heightGap_pos
        rw [hy, hl] at h3; linarith
      have e1 : x.2.label i = (m - 1) * heightGap := by rw [hl]; ring
      rw [indicator_of_mem hxB, indicator_of_notMem hxA, zero_add, ← hq _ hE hi, e1,
        mul_div_cancel_right₀ _ heightGap_pos.ne']
    · have hxA : x ∈ A := hy.trans hl
      have hxB : x ∉ B := fun h => by
        have h3 : layerMean D x.2 z = m * heightGap - heightGap := h
        have h4 := heightGap_pos
        rw [hy, hl] at h3; linarith
      have e1 : x.2.label i = (m + 1) * heightGap := by rw [hl]; ring
      rw [indicator_of_mem hxA, indicator_of_notMem hxB, add_zero, ← hp _ hE hi, e1,
        mul_div_cancel_right₀ _ heightGap_pos.ne']
  unfold surv
  rw [e, disint hF (measurableSet_rest (famMeas_of h1) c D n z), lintegral_congr_ae h2,
    lintegral_add_left (measurable_const.indicator hAm), lintegral_indicator_const hAm, lintegral_indicator_const hBm,
    hA, hB, mul_comm p, mul_comm q]

theorem surv_zero (_h1 : U6_1a) (hD : IsDirichletDomain D) (c : ℝ) {z : ℂ} (hz : z ∈ points D) : surv c 0 D m z = 1 := by
  have : IsProbabilityMeasure (gffLaw D fun _ => m * heightGap) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet hD) _
  unfold surv
  have e : {h : Fld D | z ∈ act c D m h 0} = univ := by
    ext h; exact ⟨fun _ => mem_univ _, fun _ => by show z ∈ act c D m h 0; rw [act_zero]; exact hz⟩
  rw [e, measure_univ]

theorem surv_pairs (h1 : U6_1a) (c : ℝ) (z : ℂ) (k : ℕ) :
    (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k) E c z = (1 / 2) ^ k) ∧
    (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k + 1) E (c + 1) z = (1 / 2) ^ (k + 1)) ∧
    (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k + 1) E (c - 1) z = (1 / 2) ^ (k + 1)) := by
  -- the odd clauses follow from the even one
  have odd : ∀ k : ℕ, (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k) E c z = (1 / 2) ^ k) →
      (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k + 1) E (c + 1) z = (1 / 2) ^ (k + 1)) ∧
      (∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * k + 1) E (c - 1) z = (1 / 2) ^ (k + 1)) := by
    intro k hk
    have o0 : Ok c (c * heightGap) := (ok_iff c c).2 ⟨by linarith, by linarith⟩
    constructor
    · intro E hE hz
      rw [surv_succ h1 hE c (2 * k) hz (p := 0) (q := (1 / 2) ^ k) (fun F _ _ => ite_eq_right fun h => ?_) fun F hF hzF => ?_]
      · rw [mul_zero, zero_add, pow_succ']
      · exact ((ok_iff c _).1 h).2 (by ring)
      · rw [show c + 1 - 1 = c by ring, ite_eq_left o0]; exact hk F hF hzF
    · intro E hE hz
      rw [surv_succ h1 hE c (2 * k) hz (p := (1 / 2) ^ k) (q := 0) (fun F hF hzF => ?_) (fun F _ _ => ite_eq_right fun h => ?_)]
      · rw [mul_zero, add_zero, pow_succ']
      · rw [show c - 1 + 1 = c by ring, ite_eq_left o0]; exact hk F hF hzF
      · exact ((ok_iff c _).1 h).1 (by ring)
  induction k with
  | zero =>
    have h0 : ∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * 0) E c z = (1 / 2) ^ 0 :=
      fun E hE hz => by rw [pow_zero]; exact surv_zero h1 hE c hz
    exact ⟨h0, odd 0 h0⟩
  | succ k ih =>
    have h0 : ∀ E : Window, IsDirichletDomain E → z ∈ points E → surv c (2 * (k + 1)) E c z = (1 / 2) ^ (k + 1) := by
      intro E hE hz
      have o1 : Ok c ((c + 1) * heightGap) := (ok_iff c _).2 ⟨by linarith, by linarith⟩
      have o2 : Ok c ((c - 1) * heightGap) := (ok_iff c _).2 ⟨by linarith, by linarith⟩
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, surv_succ h1 hE c (2 * k + 1) hz (p := (1 / 2) ^ (k + 1))
        (q := (1 / 2) ^ (k + 1)) (fun F hF hzF => by rw [ite_eq_left o1]; exact ih.2.1 F hF hzF)
        fun F hF hzF => by rw [ite_eq_left o2]; exact ih.2.2 F hF hzF]
      rw [← add_mul, ENNReal.add_halves, one_mul]
    exact ⟨h0, odd (k + 1) h0⟩

/-- The rational points of the window leave the sweep. -/
def Stop (V : Window) (d : ℝ) (T : Fld V) : Prop :=
  ∀ z : ℤ, d = z * heightGap → ∀ i, rationalPoint i ∈ points V → ∃ N, rationalPoint i ∉ act z V z T N

theorem stop_ae (h1 : U6_1a) (V : Window) (hV : IsDirichletDomain V) (d : ℝ) : ∀ᵐ T ∂gffLaw V (fun _ => d), Stop V d T := by
  refine ae_all_iff.2 fun z => ?_
  by_cases h : d = z * heightGap
  · subst h
    refine Eventually.mono (ae_all_iff.2 fun i => ?_) fun T hT _ => hT
    by_cases hi : rationalPoint i ∈ points V
    · have h2 := ae_point_terminates (U := V) (c := z) (μ := gffLaw V fun _ => (z : ℝ) * heightGap) (z := rationalPoint i) fun k => by
        simp only [activeAreaSet_eq]
        exact (surv_pairs h1 z (rationalPoint i) k).1 V hV hi
      exact h2.mono fun T ⟨N, hN⟩ _ => ⟨N, by rw [← activeAreaSet_eq]; exact hN N le_rfl⟩
    · exact ae_of_all _ fun T h => absurd h hi
  · exact ae_of_all _ fun T h' => absurd h' h

theorem measurable_stop (h1 : U6_1a) : MeasurableSet {y : Window × ℝ × PlaneField | Stop y.1 y.2.1 (restrictField y.1 y.2.2)} := by
  have e : {y : Window × ℝ × PlaneField | Stop y.1 y.2.1 (restrictField y.1 y.2.2)} = ⋂ z : ℤ, {y | y.2.1 = z * heightGap →
      y ∈ ⋂ i : ℕ, {y : Window × ℝ × PlaneField | rationalPoint i ∈ points y.1 →
        y ∈ ⋃ N : ℕ, {y : Window × ℝ × PlaneField | rationalPoint i ∈ act z y.1 z (restrictField y.1 y.2.2) N}ᶜ}} := by
    ext y
    simp only [Stop, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_compl_iff]
  rw [e]
  refine MeasurableSet.iInter fun z => P212.meas_imp (measurableSet_eq_fun measurable_snd.fst measurable_const)
    (MeasurableSet.iInter fun i => P212.meas_imp ((measurable_fst.prodMk measurable_const) MoT.S05M2.meas_mem)
      (MeasurableSet.iUnion fun N => ?_))
  exact (measurableSet_act (Ω := Window × ℝ × PlaneField) (U := ⊤) (famMeas_of h1) z (V := fun y => y.1) (d := fun _ => (z : ℝ))
    (h := fun y => y.2.2) (z := fun _ => rationalPoint i) measurable_fst measurable_const measurable_snd.snd measurable_const
    (fun _ => le_top) N).compl

def WallStop (J : AuxiliaryField) (W : Wall) (s : Side) : Prop := Stop (sideWindow W s) (baseMean W s * heightGap) (baseField J W s)

theorem ae_wallStop (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s, WallStop J W s := by
  have : Countable Side := Finite.to_countable
  have h0 : ∀ᵐ x ∂P202.cam p, ∀ s, WallStop x.1.1 x.2 s := by
    have h2 := ae_all_iff.2 fun s : Side => P223.ae_sides (G := Stop) (𝒱 := IsDirichletDomain) hb p s
      (fun W hW hp => P220.sideWindow_dirichlet hW hp s) (measurable_stop h1) (stop_ae h1)
    filter_upwards [h2, P209.ae_no_pole h1 hb p] with x hx hp s
    show Stop _ (baseMean x.2 s * heightGap) _
    unfold baseMean
    rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → ∀ s, WallStop x.1 W s := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => ∀ s, WallStop x.1.1 x.2 s).1 h0,
      (hh p).1.2.1] with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h := hx V hV s
    have e := (P211.sideNode_same (J := x.1) hVW s).1
    have e2 : ∀ N M : HalfNode, N = M → Stop N.domain (N.mean * heightGap) N.field →
        Stop M.domain (M.mean * heightGap) M.field := by rintro N _ rfl h; exact h
    exact e2 _ _ e h
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

/-- **In a side only addresses of bounded length lie over a given open set.** -/
theorem bounded_length {J : AuxiliaryField} {W : Wall} {s : Side} (h : WallStop J W s) {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ N, ∀ a, (P231.swp J W s a).present = true → O ⊆ points (P231.swp J W s a).domain → a.length ≤ N := by
  obtain ⟨z, hz⟩ := P211.mean_int W s
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨i, hi⟩ := P201.rat_dense (z := x) hε
  have hiO : rationalPoint i ∈ O := hb hi
  by_cases hV : rationalPoint i ∈ points (sideWindow W s)
  · obtain ⟨N, hN⟩ := h z (by rw [hz]) i hV
    refine ⟨N, fun a hp hs => ?_⟩
    by_contra hlt
    push Not at hlt
    have hia := hs hiO
    have e : a = a.take N ++ a.drop N := (List.take_append_drop N a).symm
    have hd : a.drop N ≠ [] := fun h0 => by have := List.drop_eq_nil_iff.1 h0; omega
    rw [e, P231.swp_append] at hp hia
    obtain ⟨j, r, hr⟩ := List.exists_cons_of_ne_nil hd
    have hl : Live (P231.swp J W s (a.take N)) := by rw [hr] at hp; exact (P223.fold_child hp).1
    have hm := P223.fold_domain_le _ _ hia
    refine hN ⟨a.take N, by rw [List.length_take]; omega, ?_, ?_⟩ <;> rw [← hz]
    exacts [hl, hm]
  · exact ⟨0, fun a _ hs => absurd (P231.swp_le J W s a (hs hiO)) hV⟩

end CriticalFK.P1902
