import CriticalFK.P201FibStep
import CriticalFK.P201StageLim
import CriticalFK.P201Disk

/-! P201: **filling the selected cells of a revealed layer gives a revealed layer.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped Classical

namespace CriticalFK.P201

variable {U : Window}

/-- A regular layer revealed by the field, with labels in `S`. -/
structure IsRev (U : Window) (P : Measure (Fld U)) (S : Set ℝ) (A : Fld U → Layer) : Prop where
  meas : Measurable A
  reg : ∀ᵐ h ∂P, Reg U (A h)
  lab : ∀ᵐ h ∂P, ∀ n, idx (off U (A h)) n → (A h).label n ∈ S
  ident : ∀ C : Set Layer, MeasurableSet C → ∀ φ : Test U,
    ∫ h in A ⁻¹' C, cis (h φ) ∂P =
      ∫ h in A ⁻¹' C, charGaussian (∫ z, layerMean U (A h) z * φ z) (gv (off U (A h) : Set ℂ) φ) ∂P

/-- What is used of the two-valued maps: existence on simply connected bounded domains, and joint
measurability. -/
structure Filler (U : Window) (H : (V : Window) → ℝ → Fld V → Layer) (α β : ℝ) : Prop where
  joint : Measurable fun q : Window × ℝ × Fld U =>
    if q.1 ≤ U then H q.1 q.2.1 (restrictField q.1 q.2.2) else emptyLayer
  map : ∀ V : Window, (∃ f, IsUniformization f disc (onSphere V)) → Bornology.IsBounded (points V) →
    ∀ ℓ : ℝ, TwoValuedMap V ℓ α β (H V ℓ)

theorem meas_charL (hU : Bornology.IsBounded (points U)) (φ : Test U) : Measurable fun a : Layer =>
    charGaussian (∫ z, layerMean U a z * φ z) (gv (off U a : Set ℂ) φ) := by
  refine charG_cont.measurable.comp (Measurable.prodMk ?_ ?_)
  · exact meas_int (f := fun q : Layer × ℂ => layerMean U q.1 q.2)
      (meas_lm measurable_const measurable_fst measurable_snd) φ
  · exact (presc_layer (B := 0) hU le_rfl).mg φ

/-- A two-valued map reveals a regular layer. -/
theorem tv_rev (hU : Bornology.IsBounded (points U)) {c a b : ℝ} {F : Fld U → Layer}
    (h : TwoValuedMap U c a b F) : IsRev U (gffLaw U fun _ => c) {c - a, c + b} F := by
  obtain ⟨hF, hP, -, h3, h4⟩ := h
  have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk hF
  have h5 := ae_of_ae_map hm.aemeasurable h3
  refine ⟨hF, ?_, ?_, fun C hC φ => ?_⟩
  · filter_upwards [h5] with h h6
    exact ⟨h6.1.1, h6.1.2.1, h6.2.1, h6.2.2.1⟩
  · filter_upwards [h5] with h h6 n hn
    exact h6.2.2.2 n hn
  · have h6 := h4 C hC φ
    have hb : MeasurableSet (Prod.snd ⁻¹' C : Set (Fld U × Layer)) := measurable_snd hC
    rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) hb
      (cis_cont.measurable.comp ((meas_ev φ).comp measurable_fst)).aestronglyMeasurable
      hm.aemeasurable] at h6
    refine h6.trans ?_
    exact setIntegral_map (f := fun x : Fld U × Layer =>
      charGaussian (∫ z, layerMean U x.2 z * φ z) (gv (off U x.2 : Set ℂ) φ)) hb
      ((meas_charL hU φ).comp measurable_snd).aestronglyMeasurable hm.aemeasurable

/-- A revealed layer with the two labels is the two-valued coupling. -/
theorem rev_tv {c a b : ℝ} (hP : IsProbabilityMeasure (gffLaw U fun _ => c))
    (hU : Bornology.IsBounded (points U)) {F : Fld U → Layer}
    (h : IsRev U (gffLaw U fun _ => c) {c - a, c + b} F) :
    TwoValuedCoupling U c a b ((gffLaw U fun _ => c).map fun h => (h, F h)) := by
  have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk h.meas
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP, ?_, ?_, fun C hC φ => ?_⟩
  · rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  · have h1 : MeasurableSet {x : Fld U × Layer | (U ≤ U ∧ Reg U x.2) ∧
        ∀ n, idx (off U x.2) n → x.2.label n ∈ ({c - a, c + b} : Set ℝ)} := by
      refine (((measurable_const (a := U)).prodMk measurable_snd) (meas_reg hU)).inter ?_
      have e : {x : Fld U × Layer | ∀ n, idx (off U x.2) n → x.2.label n ∈ ({c - a, c + b} : Set ℝ)} =
          ⋂ n, ({x : Fld U × Layer | idx (off U x.2) n}ᶜ ∪
            {x : Fld U × Layer | x.2.label n ∈ ({c - a, c + b} : Set ℝ)}) := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
      show MeasurableSet {x : Fld U × Layer | ∀ n, idx (off U x.2) n →
        x.2.label n ∈ ({c - a, c + b} : Set ℝ)}
      rw [e]
      exact MeasurableSet.iInter fun n =>
        ((meas_offU.comp measurable_snd) (meas_idx n)).compl.union
          (((meas_lab n).comp measurable_snd) ((measurableSet_singleton _).insert _))
    have h2 : ∀ᵐ x ∂(gffLaw U fun _ => c).map fun h => (h, F h), (U ≤ U ∧ Reg U x.2) ∧
        ∀ n, idx (off U x.2) n → x.2.label n ∈ ({c - a, c + b} : Set ℝ) := by
      rw [ae_map_iff hm.aemeasurable h1]
      filter_upwards [h.reg, h.lab] with h h1 h2
      exact ⟨⟨le_rfl, h1⟩, h2⟩
    filter_upwards [h2] with x hx
    exact ⟨(validLayer_iff _ _).2 ⟨hx.1.2.1, hx.1.2.2.1⟩, hx.1.2.2.2.1, hx.1.2.2.2.2, hx.2⟩
  · have hb : MeasurableSet (Prod.snd ⁻¹' C : Set (Fld U × Layer)) := measurable_snd hC
    rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) hb
      (cis_cont.measurable.comp ((meas_ev φ).comp measurable_fst)).aestronglyMeasurable
      hm.aemeasurable]
    refine (h.ident C hC φ).trans ?_
    exact (setIntegral_map (f := fun x : Fld U × Layer =>
      charGaussian (∫ z, layerMean U x.2 z * φ z) (gv (off U x.2 : Set ℂ) φ)) hb
      ((meas_charL hU φ).comp measurable_snd).aestronglyMeasurable hm.aemeasurable).symm

theorem mean_abs {A : Layer} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, idx (off U A) n → |A.label n| ≤ B) (z : ℂ) : |layerMean U A z| ≤ B := by
  rw [layerMean_eq]
  split_ifs with hz
  · exact h _ (ix_spec hz).1
  · simpa using hB

/-- The identity with bounded means. -/
theorem IsRev.idt {P : Measure (Fld U)} {S : Set ℝ} {A : Fld U → Layer} (h : IsRev U P S A) {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) :
    Ident P (fun h => h) A (fun a z => clip B (layerMean U a z)) (fun a => off U a) := by
  intro C hC φ
  refine (h.ident C hC φ).trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [h.lab] with ω h1
  have e : ∀ z, clip B (layerMean U (A ω) z) = layerMean U (A ω) z := fun z =>
    clip_eq (mean_abs hB (fun n hn => hS _ (h1 n hn)) z)
  simp only [e]

/-- In almost every fibre the part of the field in a cell is a Dirichlet field. -/
theorem fibre_cell (hU : Bornology.IsBounded (points U)) {B : ℝ} {a : Layer}
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hc : Chars κ (fun z => clip B (layerMean U a z)) (off U a)) {n : ℕ}
    (hb : |a.label n| ≤ B) {V : Window} (hV : V = cel (off U a) n) :
    κ.map (restrictField V) = gffLaw V (fun _ => a.label n) := by
  have hW := off_le U a
  have hVW : V ≤ off U a := by rw [hV]; exact cel_le _ _
  refine cell_law (D := rest (off U a) n) hU hW (fun z hz => hW hz.1) (hVW.trans hW) ?_ ?_ ?_ hc
  · rw [disjoint_left]; intro z h1 h2
    have h2' : z ∈ cel (off U a) n := by rw [← hV]; exact h2
    exact h1.2 (mem_cel.1 h2').2.1
  · ext z
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun h => h.1) fun h => hVW h⟩
    by_cases h : ix (off U a) z = n
    · refine Or.inr ?_
      rw [hV, ← h]; exact mem_cel_ix hz
    · exact Or.inl ⟨hz, h⟩
  · intro z hz
    have hz' : z ∈ cel (off U a) n := by rw [← hV]; exact hz
    obtain ⟨h1, h2, -⟩ := mem_cel.1 hz'
    show clip B (layerMean U a z) = _
    rw [layerMean_eq, ite_eq_left h1, h2, clip_eq hb]

/-- The event that a cell is selected. -/
def SelAt (U : Window) (Sel : Set ℝ) (a : Layer) (n : ℕ) : Prop := idx (off U a) n ∧ a.label n ∈ Sel

/-- The layer put into the cell with name `n`. -/
def FF (U : Window) (Sel : Set ℝ) (H : (V : Window) → ℝ → Fld V → Layer) (n : ℕ) (a : Layer)
    (T : Fld U) : Layer :=
  if SelAt U Sel a n then H (cel (off U a) n) (a.label n) (restrictField (cel (off U a) n) T)
  else emptyLayer

theorem meas_selAt {Sel : Set ℝ} (hSel : MeasurableSet Sel) (n : ℕ) :
    MeasurableSet {a : Layer | SelAt U Sel a n} :=
  (meas_offU (meas_idx n)).inter ((meas_lab n) hSel)

theorem meas_FF {Sel : Set ℝ} (hSel : MeasurableSet Sel) {H : (V : Window) → ℝ → Fld V → Layer}
    {α β : ℝ} (hH : Filler U H α β) (n : ℕ) :
    Measurable fun q : Layer × Fld U => FF U Sel H n q.1 q.2 := by
  have h1 : Measurable fun q : Layer × Fld U => (cel (off U q.1) n, q.1.label n, q.2) :=
    (((meas_cel n).comp meas_offU).comp measurable_fst).prodMk
      (((meas_lab n).comp measurable_fst).prodMk measurable_snd)
  have h2 := hH.joint.comp h1
  refine Measurable.ite (measurable_fst (meas_selAt hSel n)) ?_ measurable_const
  refine meas_eq h2 fun q => ?_
  exact (ite_eq_left ((cel_le (off U q.1) n).trans (off_le _ _))).symm

end CriticalFK.P201
