import CriticalFK.P201Fill

/-! P201: **filling the selected cells of a revealed layer gives a revealed layer**: the main theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {Sel : Set ℝ} {H : (V : Window) → ℝ → Fld V → Layer} {α β B : ℝ}

/-- The record of all fillings. -/
def recA (U : Window) (Sel : Set ℝ) (H : (V : Window) → ℝ → Fld V → Layer) (A : Fld U → Layer)
    (h : Fld U) : Rec := (A h, fun n => FF U Sel H n (A h) h)

/-- The filled layer of the field. -/
def fillA (U : Window) (Sel : Set ℝ) (H : (V : Window) → ℝ → Fld V → Layer) (A : Fld U → Layer)
    (h : Fld U) : Layer := fillL U Sel (recA U Sel H A h)

theorem meas_recA (hSel : MeasurableSet Sel) (hH : Filler U H α β) {A : Fld U → Layer}
    (hA : Measurable A) : Measurable (recA U Sel H A) :=
  hA.prodMk (measurable_pi_iff.2 fun n => (meas_FF hSel hH n).comp (hA.prodMk measurable_id))

/-- The labels after the filling. -/
def newS (S Sel : Set ℝ) (α β : ℝ) : Set ℝ :=
  {s | (s ∈ S ∧ s ∉ Sel) ∨ ∃ t ∈ S, t ∈ Sel ∧ (s = t - α ∨ s = t + β)}

/-- What the filling of one cell is. -/
def CellGood (U : Window) (Sel : Set ℝ) (α β : ℝ) (n : ℕ) (a g : Layer) : Prop :=
  SelAt U Sel a n → Reg (cel (off U a) n) g ∧
    ∀ k, idx (off (cel (off U a) n) g) k → g.label k = a.label n - α ∨ g.label k = a.label n + β

theorem meas_cellGood (hU : Bornology.IsBounded (points U)) (hSel : MeasurableSet Sel) (n : ℕ) :
    MeasurableSet {q : Layer × Layer | CellGood U Sel α β n q.1 q.2} := by
  have h1 : Measurable fun q : Layer × Layer => cel (off U q.1) n :=
    ((meas_cel n).comp meas_offU).comp measurable_fst
  have h2 : MeasurableSet {q : Layer × Layer | cel (off U q.1) n ≤ U ∧ Reg (cel (off U q.1) n) q.2} :=
    (h1.prodMk measurable_snd) (meas_reg hU)
  have h3 : Measurable fun q : Layer × Layer => off (cel (off U q.1) n) q.2 :=
    meas_off.comp (h1.prodMk measurable_snd)
  have hl : Measurable fun q : Layer × Layer => q.1.label n := (meas_lab n).comp measurable_fst
  have h4 : ∀ k, MeasurableSet {q : Layer × Layer | q.2.label k = q.1.label n - α} := fun k =>
    measurableSet_eq_fun ((meas_lab k).comp measurable_snd) (hl.sub_const _)
  have h5 : ∀ k, MeasurableSet {q : Layer × Layer | q.2.label k = q.1.label n + β} := fun k =>
    measurableSet_eq_fun ((meas_lab k).comp measurable_snd) (hl.add_const _)
  have e : {q : Layer × Layer | CellGood U Sel α β n q.1 q.2} =
      {q : Layer × Layer | SelAt U Sel q.1 n}ᶜ ∪
        ({q : Layer × Layer | cel (off U q.1) n ≤ U ∧ Reg (cel (off U q.1) n) q.2} ∩
          ⋂ k, ({q : Layer × Layer | idx (off (cel (off U q.1) n) q.2) k}ᶜ ∪
            ({q : Layer × Layer | q.2.label k = q.1.label n - α} ∪
              {q : Layer × Layer | q.2.label k = q.1.label n + β}))) := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, CellGood,
      imp_iff_not_or, (cel_le (off U q.1) n).trans (off_le U q.1), true_and]
  rw [e]
  exact (measurable_fst (meas_selAt hSel n)).compl.union (h2.inter (MeasurableSet.iInter fun k =>
    (h3 (meas_idx k)).compl.union ((h4 k).union (h5 k))))

section
variable (hU : Bornology.IsBounded (points U)) {P : Measure (Fld U)} [IsProbabilityMeasure P]
  {S : Set ℝ} (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) (hSm : MeasurableSet S)
  (hSel : MeasurableSet Sel) (hH : Filler U H α β) {A : Fld U → Layer} (hA : IsRev U P S A)
include hU hB hS hSm hSel hH hA

omit [IsProbabilityMeasure P] hB hS hSel hH in
/-- Almost every value of the layer is good. -/
theorem ae_val : ∀ᵐ a ∂P.map A, Reg U a ∧ ∀ n, idx (off U a) n → a.label n ∈ S := by
  have h1 : MeasurableSet {a : Layer | (U ≤ U ∧ Reg U a) ∧ ∀ n, idx (off U a) n → a.label n ∈ S} := by
    refine (((measurable_const (a := U)).prodMk measurable_id) (meas_reg hU)).inter ?_
    have e : {a : Layer | ∀ n, idx (off U a) n → a.label n ∈ S} =
        ⋂ n, ({a : Layer | idx (off U a) n}ᶜ ∪ {a : Layer | a.label n ∈ S}) := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    show MeasurableSet {a : Layer | ∀ n, idx (off U a) n → a.label n ∈ S}
    rw [e]
    exact MeasurableSet.iInter fun n => (meas_offU (meas_idx n)).compl.union ((meas_lab n) hSm)
  have h2 : ∀ᵐ a ∂P.map A, (U ≤ U ∧ Reg U a) ∧ ∀ n, idx (off U a) n → a.label n ∈ S := by
    rw [ae_map_iff hA.meas.aemeasurable h1]
    filter_upwards [hA.reg, hA.lab] with h h1 h2
    exact ⟨⟨le_rfl, h1⟩, h2⟩
  filter_upwards [h2] with a ha
  exact ⟨ha.1.2, ha.2⟩

/-- The fillings are regular and have the expected labels. -/
theorem ae_cellGood : ∀ᵐ h ∂P, ∀ n, CellGood U Sel α β n (A h) (FF U Sel H n (A h) h) := by
  rw [ae_all_iff]
  intro n
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU measurable_id hA.meas (presc_layer hU hB) (hA.idt hB hS)
  have hPr : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 inferInstance
  have mQ : MeasurableSet {q : Layer × Fld U | CellGood U Sel α β n q.1 (FF U Sel H n q.1 q.2)} :=
    (measurable_fst.prodMk (meas_FF hSel hH n)) (meas_cellGood hU hSel n)
  have h1 : ∀ᵐ q ∂(P.map A) ⊗ₘ K, CellGood U Sel α β n q.1 (FF U Sel H n q.1 q.2) := by
    rw [Measure.ae_compProd_iff mQ]
    filter_upwards [hch, ae_val hU hSm hA] with a h2 h3
    by_cases hs : SelAt U Sel a n
    · have hV : cel (off U a) n = cel (off U a) n := rfl
      obtain ⟨h4, h5⟩ := cell_dirichlet hU h3.1 hs.1
      have h6 := tv_rev h5 (hH.map _ h4 h5 (a.label n))
      have h7 := fibre_cell hU h2 (hS _ (h3.2 n hs.1)) hV
      have hVU : cel (off U a) n ≤ U := (cel_le _ _).trans (off_le _ _)
      have h8 := h6.reg
      have h9 := h6.lab
      rw [← h7] at h8 h9
      filter_upwards [ae_of_ae_map (res_meas hVU).aemeasurable h8,
        ae_of_ae_map (res_meas hVU).aemeasurable h9] with T g1 g2 _
      have e : FF U Sel H n a T = H (cel (off U a) n) (a.label n) (restrictField (cel (off U a) n) T) :=
        ite_eq_left hs
      show Reg _ (FF U Sel H n a T) ∧ ∀ k, idx (off _ (FF U Sel H n a T)) k → _
      rw [e]
      exact ⟨g1, g2⟩
    · exact ae_of_all _ fun T h => absurd h hs
  rw [← hj] at h1
  exact ae_of_ae_map (hA.meas.prodMk measurable_id).aemeasurable h1

/-- The identity at every finite stage. -/
theorem ident_stage (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) (N : ℕ) : Ident P (fun h => h) (fun h => trunc N (recA U Sel H A h))
    (SM U Sel B (· < N)) (SW U Sel (· < N)) := by
  have mr := meas_recA hSel hH hA.meas
  induction N with
  | zero =>
    intro C hC φ
    have hC' : MeasurableSet {a : Layer | ((a, fun _ => emptyLayer) : Rec) ∈ C} :=
      (measurable_id.prodMk measurable_const) hC
    have h1 := hA.idt hB hS _ hC' φ
    have e : (fun h => trunc 0 (recA U Sel H A h)) ⁻¹' C =
        A ⁻¹' {a : Layer | ((a, fun _ => emptyLayer) : Rec) ∈ C} := by
      ext h
      show trunc 0 (recA U Sel H A h) ∈ C ↔ ((A h, fun _ => emptyLayer) : Rec) ∈ C
      have : trunc 0 (recA U Sel H A h) = (A h, fun _ => emptyLayer) :=
        by
        refine Prod.ext rfl (funext fun n => ?_)
        show (if n < 0 then FF U Sel H n (A h) h else emptyLayer) = _
        exact ite_eq_right (Nat.not_lt_zero n)
      rw [this]
    rw [e, h1]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    have e1 : ∀ z, SM U Sel B (· < 0) (trunc 0 (recA U Sel H A h)) z = clip B (layerMean U (A h) z) := by
      intro z
      have hx : (trunc 0 (recA U Sel H A h)).1 = A h := rfl
      unfold SM
      rw [hx, layerMean_eq U (A h) z]
      by_cases h1 : z ∈ off U (A h)
      · rw [ite_eq_left h1, ite_eq_left h1,
          ite_eq_right (fun h2 : Act Sel (· < 0) (A h) _ => absurd h2.1 (Nat.not_lt_zero _))]
      · rw [ite_eq_right h1, ite_eq_right h1]
        unfold clip
        rw [min_eq_right hB, max_eq_right (by linarith)]
    have e2 : SW U Sel (· < 0) (trunc 0 (recA U Sel H A h)) = off U (A h) := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h'.1 (Nat.not_lt_zero _)⟩⟩
    show charGaussian (∫ z, clip B (layerMean U (A h) z) * φ z) (gv (off U (A h) : Set ℂ) φ) =
      charGaussian (∫ z, SM U Sel B (· < 0) (trunc 0 (recA U Sel H A h)) z * φ z)
        (gv (SW U Sel (· < 0) (trunc 0 (recA U Sel H A h)) : Set ℂ) φ)
    rw [e2]
    simp only [e1]
  | succ N ih =>
    have mt : Measurable fun h => trunc N (recA U Sel H A h) := (meas_trunc N).comp mr
    have mF : Measurable (Function.uncurry fun (x : Rec) (T : Fld U) => FF U Sel H N x.1 T) :=
      (meas_FF hSel hH N).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have mup : Measurable fun q : Rec × Layer => ((q.1.1, Function.update q.1.2 N q.2) : Rec) := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun n => ?_)
      by_cases h : n = N
      · subst h; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply n).comp (measurable_snd.comp measurable_fst)
    have hP1 := presc_stage (p := (· < N + 1)) hU hSel hB
    have hP' : Presc U B (fun q : Rec × Layer => SM U Sel B (· < N + 1) (q.1.1, Function.update q.1.2 N q.2))
        (fun q : Rec × Layer => SW U Sel (· < N + 1) (q.1.1, Function.update q.1.2 N q.2)) :=
      ⟨fun q => hP1.mz _, fun q => hP1.bd _, fun q => hP1.le _, fun φ => (hP1.mm φ).comp mup,
        fun φ => (hP1.mg φ).comp mup⟩
    have hval : ∀ᵐ x ∂P.map (fun h => trunc N (recA U Sel H A h)),
        Reg U x.1 ∧ ∀ n, idx (off U x.1) n → x.1.label n ∈ S := by
      have h1 := ae_val hU hSm hA
      have h2 : P.map A = (P.map fun h => trunc N (recA U Sel H A h)).map Prod.fst := by
        rw [Measure.map_map measurable_fst mt]; rfl
      rw [h2] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    have hstep := step hU measurable_id mt (presc_stage hU hSel hB) ih mF hP' (by
      filter_upwards [hval] with x hx
      by_cases hs : SelAt U Sel x.1 N
      · obtain ⟨h4, h5⟩ := cell_dirichlet hU hx.1 hs.1
        have hT := hH.map _ h4 h5 (x.1.label N)
        have h6 := tv_rev h5 hT
        have hVU : cel (off U x.1) N ≤ U := (cel_le _ _).trans (off_le _ _)
        have hR : Reveals (cel (off U x.1) N) (x.1.label N) (H (cel (off U x.1) N) (x.1.label N))
            (fun s z => clip B (layerMean (cel (off U x.1) N) s z)) (off (cel (off U x.1) N)) := by
          refine h6.idt hB fun s hs' => ?_
          have h9 := hS' _ (hx.2 N hs.1) hs.2
          rcases hs' with rfl | rfl
          · exact h9.1
          · exact h9.2
        have h7 := fib_fill hU hB hSel hs.2 (hS _ (hx.2 N hs.1)) rfl h6.meas hR
        have e : FF U Sel H N x.1 = fun T : Fld U =>
            H (cel (off U x.1) N) (x.1.label N) (restrictField (cel (off U x.1) N) T) :=
          funext fun T => ite_eq_left hs
        rw [e]
        exact h7
      · have e : FF U Sel H N x.1 = fun _ => emptyLayer := funext fun T => ite_eq_right hs
        rw [e]
        exact fib_skip hs emptyLayer)
    intro C hC φ
    have h8 := hstep _ (mup hC) φ
    have e : ∀ h, ((trunc N (recA U Sel H A h)).1, Function.update (trunc N (recA U Sel H A h)).2 N
        (FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) = trunc (N + 1) (recA U Sel H A h) := by
      intro h
      refine Prod.ext rfl (funext fun n => ?_)
      show Function.update (fun n => if n < N then _ else _) N _ n = if n < N + 1 then _ else _
      by_cases h1 : n = N
      · subst h1
        rw [Function.update_self, ite_eq_left n.lt_succ_self]; rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : n < N
        · rw [ite_eq_left h2, ite_eq_left (h2.trans N.lt_succ_self)]
        · rw [ite_eq_right h2, ite_eq_right (fun h3 => h1 (le_antisymm (Nat.lt_succ_iff.1 h3) (not_lt.1 h2)))]
    have e' : (fun h => (trunc N (recA U Sel H A h), FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) ⁻¹'
        ((fun q : Rec × Layer => ((q.1.1, Function.update q.1.2 N q.2) : Rec)) ⁻¹' C) =
        (fun h => trunc (N + 1) (recA U Sel H A h)) ⁻¹' C := by
      ext h
      show ((trunc N (recA U Sel H A h)).1, Function.update (trunc N (recA U Sel H A h)).2 N
        (FF U Sel H N (trunc N (recA U Sel H A h)).1 h)) ∈ C ↔ trunc (N + 1) (recA U Sel H A h) ∈ C
      rw [e]
    simp only [id_eq, e] at h8
    rw [e'] at h8
    exact h8

/-- **Filling theorem.** -/
theorem fill (hS' : ∀ s ∈ S, s ∈ Sel → |s - α| ≤ B ∧ |s + β| ≤ B) :
    IsRev U P (newS S Sel α β) (fillA U Sel H A) := by
  have mr := meas_recA hSel hH hA.meas
  have hG : ∀ᵐ h ∂P, GR U Sel (recA U Sel H A h) := by
    filter_upwards [hA.reg, ae_cellGood hU hB hS hSm hSel hH hA] with h h1 h2
    exact ⟨h1, fun n hn hs => (h2 n ⟨hn, hs⟩).1⟩
  have hL : ∀ᵐ h ∂P, ∀ n, idx (off U (fillA U Sel H A h)) n →
      (fillA U Sel H A h).label n ∈ newS S Sel α β := by
    filter_upwards [hG, hA.lab, ae_cellGood hU hB hS hSm hSel hH hA] with h h1 h2 h3 n hn
    obtain ⟨i, hi, h4 | ⟨h4, j, hj, h5⟩⟩ := fill_labels h1 hn
    · exact Or.inl ⟨by rw [show (fillA U Sel H A h).label n = _ from h4.2]; exact h2 i hi, by
        rw [show (fillA U Sel H A h).label n = _ from h4.2]; exact h4.1⟩
    · refine Or.inr ⟨_, h2 i hi, h4, ?_⟩
      rw [show (fillA U Sel H A h).label n = _ from h5]
      exact (h3 i ⟨hi, h4⟩).2 j hj
  have hSn : ∀ s ∈ newS S Sel α β, |s| ≤ B := by
    rintro s (h | ⟨t, h1, h2, h3 | h3⟩)
    · exact hS s h.1
    · rw [h3]; exact (hS' t h1 h2).1
    · rw [h3]; exact (hS' t h1 h2).2
  refine ⟨(meas_fillL hSel).comp mr, hG.mono fun h h1 => fill_reg h1, hL, fun C hC φ => ?_⟩
  have h1 := ident_lim hU hSel hB measurable_id mr
    (ident_stage hU hB hS hSm hSel hH hA hS') (fillL U Sel ⁻¹' C) ((meas_fillL hSel) hC) φ
  refine h1.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hG, hL] with h h2 h3
  have e1 : ∀ z, SM U Sel B (fun _ => True) (recA U Sel H A h) z = layerMean U (fillA U Sel H A h) z := by
    intro z
    rw [← fill_mean h2 hB z]
    exact clip_eq (mean_abs hB (fun n hn => hSn _ (h3 n hn)) z)
  have e2 : off U (fillA U Sel H A h) = SW U Sel (fun _ => True) (recA U Sel H A h) := off_fill h2
  show charGaussian (∫ z, SM U Sel B (fun _ => True) (recA U Sel H A h) z * φ z)
    (gv (SW U Sel (fun _ => True) (recA U Sel H A h) : Set ℂ) φ) = _
  rw [e2]
  simp only [e1]

end
end CriticalFK.P201
