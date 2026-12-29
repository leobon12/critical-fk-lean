import CriticalFK.P214Survive
import CriticalFK.P214Null
import CriticalFK.P212Layer

/-! The probability that some live node of depth `n` carries a bad layer: recursion over the first layer. The bound is
proportional to the area of the window, and a step passes it to the cells with the weights 1/2 of the two labels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- The layer of a node. -/
def lay (N : HalfNode) : Layer := halfLayer N.domain N.mean N.field

/-- Some live node of depth `n` has its window and layer in `Z`. -/
def ev (Z : Set (Window × Layer)) (c : ℝ) (n : ℕ) (E : Window) (m : ℝ) : Set (Fld E) :=
  {h | ∃ a : List ℕ, a.length = n ∧ Live (from' c E m h a) ∧ ((from' c E m h a).domain, lay (from' c E m h a)) ∈ Z}

theorem ev_zero (Z : Set (Window × Layer)) (c : ℝ) (E : Window) (m : ℝ) :
    ev Z c 0 E m = {h | (E, halfLayer E m h) ∈ Z} := by
  ext h
  constructor
  · rintro ⟨a, ha, -, hz⟩
    rw [List.length_eq_zero_iff.1 ha] at hz; exact hz
  · exact fun hz => ⟨[], rfl, ⟨rfl, rfl⟩, hz⟩

variable {Z : Set (Window × Layer)}

theorem measurable_ev (hs : FamMeas) (hZ : MeasurableSet Z) (c : ℝ) {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V) (hd : Measurable d) (hh : Measurable h)
    (hle : ∀ ω, V ω ≤ U) (n : ℕ) : MeasurableSet {ω | restrictField (V ω) (h ω) ∈ ev Z c n (V ω) (d ω)} := by
  have e : {ω | restrictField (V ω) (h ω) ∈ ev Z c n (V ω) (d ω)} = ⋃ a : List ℕ, {ω | a.length = n ∧
      ((from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).present = true ∧
        (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).active = true) ∧
      ((from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain,
        lay (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a)) ∈ Z} := by
    ext ω; simp only [mem_iUnion]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun a => ?_
  have H := data_from hs c hV hd hh hle a
  have hD : ∀ ω, (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain ≤ V ω := fun ω => from_domain_le _ _ _ _ _
  have hL := meas_layer hs H.dom H.mean hh fun ω => (hD ω).trans (hle ω)
  have e2 : (fun ω => halfLayer (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain
      (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).mean
      (restrictField (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain (h ω))) =
      fun ω => lay (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a) := by
    funext ω
    exact congrArg (halfLayer _ _) ((from_field c _ _ _ a).trans
      (MoT.S03S2.rest_rest (hD ω) (hle ω) (h ω))).symm
  rw [e2] at hL
  exact (MeasurableSet.const _).inter ((H.pres.inter H.acti).inter ((H.dom.prodMk hL) hZ))

/-- The first layer. -/
theorem mem_ev_succ (c : ℝ) (n : ℕ) (E : Window) (m : ℝ) (h : Fld E) : h ∈ ev Z c (n + 1) E m ↔
    ∃ i, CellIndex E (halfLayer E m h) i ∧ Ok c ((halfLayer E m h).label i) ∧
      restrictField (cell E (halfLayer E m h) i) h ∈
        ev Z c n (cell E (halfLayer E m h) i) ((halfLayer E m h).label i / heightGap) := by
  constructor
  · rintro ⟨a, ha, hl, hz⟩
    cases a with
    | nil => simp at ha
    | cons i a =>
      have h1 := from_cons_index c E m h i a hl.1
      have h2 := from_cons_ok c E m h i a hl
      rw [from_cons c E m h i a h1 h2] at hl hz
      exact ⟨i, h1, h2, a, by simpa using ha, hl, hz⟩
  · rintro ⟨i, h1, h2, a, ha, hl, hz⟩
    refine ⟨i :: a, by simp [ha], ?_, ?_⟩ <;> rw [from_cons c E m h i a h1 h2]
    exacts [hl, hz]

/-- The rest of the sweep given the first layer. -/
def restEv (Z : Set (Window × Layer)) (c : ℝ) (n : ℕ) (E : Window) (i : ℕ) : Set (Layer × Fld E) :=
  {p | CellIndex E p.1 i ∧ Ok c (p.1.label i) ∧
    restrictField (cell E p.1 i) p.2 ∈ ev Z c n (cell E p.1 i) (p.1.label i / heightGap)}

theorem measurable_restEv (hs : FamMeas) (hZ : MeasurableSet Z) (c : ℝ) (n : ℕ) (E : Window) (i : ℕ) :
    MeasurableSet (restEv Z c n E i) := by
  have h1 := (measurable_fst : Measurable (Prod.fst : Layer × Fld E → Layer)) (measurableSet_indexAt E i)
  have h2 := (measurable_fst : Measurable (Prod.fst : Layer × Fld E → Layer)) (measurableSet_ok c i)
  have h3 := measurable_ev (Ω := Layer × Fld E) (U := E) hs hZ c (V := fun p => cell E p.1 i)
    (d := fun p => p.1.label i / heightGap) (h := fun p => p.2) ((measurable_cellAt E i).comp measurable_fst)
    (((P202.measurable_label_apply i).comp measurable_fst).div_const _) measurable_snd
    (fun p => P202.cell_le' E p.1 i) n
  exact h1.inter (h2.inter h3)

theorem measurable_ev_self (hs : FamMeas) (hZ : MeasurableSet Z) (c : ℝ) (n : ℕ) (E : Window) (m : ℝ) :
    MeasurableSet (ev Z c n E m) := by
  have h := measurable_ev (Ω := Fld E) (U := E) hs hZ c (V := fun _ => E) (d := fun _ => m) (h := fun h => h)
    measurable_const measurable_const measurable_id (fun _ => le_rfl) n
  simp only [restrictField_self'] at h
  exact h

/-- The part of the window with a given label. -/
def lev (E : Window) (A : Layer) (l : ℝ) : Set ℂ := {z | z ∈ points E ∧ layerMean E A z = l}

theorem meas_lev (E : Window) (l : ℝ) : MeasurableSet {p : Layer × ℂ | p.2 ∈ lev E p.1 l} := by
  have h2 := P202.measurable_layerMean
  generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
  have e : (fun p : Layer × ℂ => layerMean E p.1 p.2) = fun p => g ((E, p.1), p.2) := by rw [← hg]
  have hm : Measurable fun p : Layer × ℂ => layerMean E p.1 p.2 := by
    rw [e]
    exact h2.comp (Measurable.prodMk (f := fun p : Layer × ℂ => (E, p.1)) (g := fun p : Layer × ℂ => p.2)
      (Measurable.prodMk (f := fun _ : Layer × ℂ => E) (g := fun p : Layer × ℂ => p.1) measurable_const measurable_fst)
      measurable_snd)
  exact (measurable_snd E.isOpen.measurableSet).inter (hm (measurableSet_singleton l))

/-- The expected area with one label is half of the area. -/
theorem expect_lev (h1 : U6_1a) {E : Window} (hE : Dom E) (m : ℝ) :
    (∫⁻ x, volume (lev E x.2 (m * heightGap + heightGap)) ∂joint E m) = 1 / 2 * volume (points E) ∧
    (∫⁻ x, volume (lev E x.2 (m * heightGap - heightGap)) ∂joint E m) = 1 / 2 * volume (points E) := by
  obtain ⟨hF, hP⟩ := half_map h1 hE.1 m
  have hprob : IsProbabilityMeasure (joint E m) := hP.1
  have key : ∀ l : ℝ, (∀ z ∈ points E, joint E m {x | layerMean E x.2 z = l} = 1 / 2) →
      (∫⁻ x, volume (lev E x.2 l) ∂joint E m) = 1 / 2 * volume (points E) := by
    intro l hl
    have hS : MeasurableSet {p : (Fld E × Layer) × ℂ | p.2 ∈ lev E p.1.2 l} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) (meas_lev E l)
    have h2 : (∫⁻ x, volume (lev E x.2 l) ∂joint E m) = ∫⁻ z, joint E m {x | z ∈ lev E x.2 l} :=
      (Measure.prod_apply (μ := joint E m) (ν := volume) hS).symm.trans (Measure.prod_apply_symm hS)
    have h3 : (fun z => joint E m {x | z ∈ lev E x.2 l}) = (points E).indicator fun _ => 1 / 2 := by
      funext z
      by_cases hz : z ∈ points E
      · rw [indicator_of_mem hz, ← hl z hz]
        congr 1; ext x; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      · rw [indicator_of_notMem hz]
        have : {x : Fld E × Layer | z ∈ lev E x.2 l} = ∅ := eq_empty_of_forall_notMem fun x h => hz h.1
        rw [this, measure_empty]
    have hmE : MeasurableSet (points E) := E.isOpen.measurableSet
    rw [h2, h3, lintegral_indicator_const hmE]
  have hh := fun z hz => half_half heightGap_pos (P202.admissible_of_dirichlet hE.1) (P202.ne_univ_of_dirichlet hE.1) hP
    (z := z) hz
  exact ⟨key _ fun z hz => (hh z hz).1, key _ fun z hz => (hh z hz).2⟩

/-- The cells of almost every half-layer are Jordan windows. -/
theorem jordan_cells (h1 : U6_1a) (h2 : L6_5_identification) {E : Window} (hE : IsJordanWindow E) (m : ℝ) :
    ∀ᵐ x ∂joint E m, ∀ i, CellIndex E x.2 i → IsJordanWindow (cell E x.2 i) := by
  obtain ⟨x, y, hxy⟩ := exists_ordinary hE
  refine P212.ae_graph_of (half_map h1 (dirichlet_of_jordan hE).1 m).1
    (p := fun _ A => ∀ i, CellIndex E A i → IsJordanWindow (cell E A i)) ?_
  filter_upwards [h2.fixed hE m (fun _ => x) (fun _ => y) (fun _ => hxy)] with h h3 i hi
  exact (h3.2.2.1 i hi).1

/-- **One step of the recursion.** -/
theorem ev_step (h1 : U6_1a) (h2 : L6_5_identification) (hZ : MeasurableSet Z) (c : ℝ) (n : ℕ) {m : ℝ} {p q : ℝ≥0∞}
    (hp : ∀ F : Window, IsJordanWindow F → Ok c ((m + 1) * heightGap) →
      (gffLaw F fun _ => (m + 1) * heightGap) (ev Z c n F (m + 1)) ≤ p * volume (points F))
    (hq : ∀ F : Window, IsJordanWindow F → Ok c ((m - 1) * heightGap) →
      (gffLaw F fun _ => (m - 1) * heightGap) (ev Z c n F (m - 1)) ≤ q * volume (points F))
    {E : Window} (hE : IsJordanWindow E) :
    (gffLaw E fun _ => m * heightGap) (ev Z c (n + 1) E m) ≤ (1 / 2 * p + 1 / 2 * q) * volume (points E) := by
  have hD := dirichlet_of_jordan hE
  obtain ⟨hF, hP⟩ := half_map h1 hD.1 m
  have hprob : IsProbabilityMeasure (joint E m) := hP.1
  have hs := famMeas_of h1
  set lp := m * heightGap + heightGap with hlp
  set lq := m * heightGap - heightGap with hlq
  have e : ev Z c (n + 1) E m = {h | (halfLayer E m h, h) ∈ ⋃ i, restEv Z c n E i} := by
    ext h
    rw [mem_ev_succ]
    simp only [mem_ofPred_eq, mem_iUnion]; rfl
  have hbound : ∀ᵐ x ∂joint E m, P202.fibre E (joint E m) x.2 (Prod.mk x.2 ⁻¹' ⋃ i, restEv Z c n E i) ≤
      p * volume (lev E x.2 lp) + q * volume (lev E x.2 lq) := by
    filter_upwards [hP.2.2.1, P202.fibre_cell (P202.admissible_of_dirichlet hD.1) hP, jordan_cells h1 h2 hE m]
      with x hv hf hj
    have hmeas : ∀ l, MeasurableSet (lev E x.2 l) := fun l => measurable_prodMk_left (meas_lev E l)
    have hc : ∀ i, MeasurableSet (points (cell E x.2 i)) := fun i => (cell E x.2 i).isOpen.measurableSet
    have hterm : ∀ i, P202.fibre E (joint E m) x.2 (Prod.mk x.2 ⁻¹' restEv Z c n E i) ≤
        p * volume (lev E x.2 lp ∩ points (cell E x.2 i)) + q * volume (lev E x.2 lq ∩ points (cell E x.2 i)) := by
      intro i
      by_cases hI : CellIndex E x.2 i ∧ Ok c (x.2.label i)
      · obtain ⟨hI, ho⟩ := hI
        have hr : Measurable (restrictField (U := E) (cell E x.2 i)) :=
          Lib.N2_3R.measurable_restrictField (P202.cell_le' E x.2 i)
        have hEv := measurable_ev_self hs hZ c n (cell E x.2 i) (x.2.label i / heightGap)
        have h3 : P202.fibre E (joint E m) x.2 (Prod.mk x.2 ⁻¹' restEv Z c n E i) ≤
            (gffLaw (cell E x.2 i) fun _ => x.2.label i)
              (ev Z c n (cell E x.2 i) (x.2.label i / heightGap)) := by
          rw [← hf i hI, Measure.map_apply hr hEv]
          exact measure_mono fun h hh => hh.2.2
        have hall : ∀ l, x.2.label i = l → lev E x.2 l ∩ points (cell E x.2 i) = points (cell E x.2 i) := fun l hl =>
          inter_eq_right.2 fun z hz => ⟨P202.cell_le' E x.2 i hz, (P202.layerMean_of_mem hz).trans hl⟩
        rcases hv.2.2.2 i hI with hl | hl
        · have e1 : x.2.label i = (m - 1) * heightGap := by rw [hl]; ring
          have e2 : x.2.label i / heightGap = m - 1 := by rw [e1, mul_div_cancel_right₀ _ heightGap_pos.ne']
          rw [e2, e1] at h3
          rw [hall lq hl]
          exact (h3.trans (hq _ (hj i hI) (e1 ▸ ho))).trans le_add_self
        · have e1 : x.2.label i = (m + 1) * heightGap := by rw [hl]; ring
          have e2 : x.2.label i / heightGap = m + 1 := by rw [e1, mul_div_cancel_right₀ _ heightGap_pos.ne']
          rw [e2, e1] at h3
          rw [hall lp hl]
          exact (h3.trans (hp _ (hj i hI) (e1 ▸ ho))).trans le_self_add
      · have : Prod.mk x.2 ⁻¹' restEv Z c n E i = ∅ := eq_empty_of_forall_notMem fun h hh => hI ⟨hh.1, hh.2.1⟩
        rw [this, measure_empty]; exact bot_le
    have hsum : ∀ l, ∑' i, volume (lev E x.2 l ∩ points (cell E x.2 i)) ≤ volume (lev E x.2 l) := fun l => by
      rw [← measure_iUnion (fun i j hij => disjoint_left.2 fun z hz hz' => hij (P202.cell_unique hz.2 hz'.2))
        fun i => (hmeas l).inter (hc i)]
      exact measure_mono (iUnion_subset fun i => inter_subset_left)
    rw [preimage_iUnion]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hterm).trans ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul' le_rfl (hsum _)) (mul_le_mul' le_rfl (hsum _))
  have hm : ∀ l, Measurable fun x : Fld E × Layer => volume (lev E x.2 l) := fun l =>
    (measurable_measure_prodMk_left (meas_lev E l)).comp measurable_snd
  obtain ⟨h5, h6⟩ := expect_lev h1 hD m
  rw [e, disint hF (MeasurableSet.iUnion fun i => measurable_restEv hs hZ c n E i)]
  refine (lintegral_mono_ae hbound).trans (le_of_eq ?_)
  rw [lintegral_add_left ((hm lp).const_mul p), lintegral_const_mul _ (hm lp), lintegral_const_mul _ (hm lq), h5, h6]
  ring

end CriticalFK.P214

#print axioms CriticalFK.P214.ev_step
