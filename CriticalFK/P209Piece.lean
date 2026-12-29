import CriticalFK.P209Index
import CriticalFK.P209Star
import CriticalFK.P205Carath

/-! P209: the exterior bound for a set of pairs (field, wall) which has at most one wall for each
field: a sum over such walls is an integral over the field alone. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10

variable {S : Set (AuxiliaryField × ℕ)} (hS : NullMeasurableSet S ct)
include hS

theorem section_null (n : ℕ) : NullMeasurableSet {J : AuxiliaryField | (J, n) ∈ S} auxiliaryLaw := by
  obtain ⟨S', hS', he⟩ := hS
  refine ⟨{J | (J, n) ∈ S'}, (emb n).measurable hS', ?_⟩
  have h := ae_ct.1 (eventuallyEqSet_iff.1 he)
  exact eventuallyEqSet_iff.2 (h.mono fun J hJ => hJ n)

theorem ae_on_sec {R : AuxiliaryField × ℕ → Prop} (h : ∀ᵐ x ∂ct.restrict S, R x) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ n, (J, n) ∈ S → R (J, n) :=
  ae_ct.1 ((ae_restrict_iff'₀ hS).1 h)

/-- A function of the field which reads `H` at the wall of `S` is measurable. -/
theorem sel_aem {Z : Type*} [MeasurableSpace Z] {H : AuxiliaryField × ℕ → Z} (hH : AEMeasurable H (ct.restrict S))
    {k : AuxiliaryField → Z} (hk : ∀ᵐ J ∂auxiliaryLaw, ∀ n, (J, n) ∈ S → k J = H (J, n)) {z₀ : Z}
    (hk0 : ∀ᵐ J ∂auxiliaryLaw, (∀ n, (J, n) ∉ S) → k J = z₀) : AEMeasurable k auxiliaryLaw := by
  obtain ⟨H', hH', he⟩ := hH
  have he' := ae_on_sec hS he
  let E : ℕ → Set AuxiliaryField := fun m => m.casesOn {J | ∀ n, (J, n) ∉ S} fun n => {J | (J, n) ∈ S}
  have hr : NullMeasurableSet {J : AuxiliaryField | ∀ n, (J, n) ∉ S} auxiliaryLaw := by
    have : {J : AuxiliaryField | ∀ n, (J, n) ∉ S} = ⋂ n, {J | (J, n) ∈ S}ᶜ := by
      ext J; simp
    rw [this]
    exact NullMeasurableSet.iInter fun n => (section_null hS n).compl
  refine P205.aem_of_windows (E := E) ?_ fun m => ?_
  · refine eq_univ_of_forall fun J => ?_
    by_cases h : ∃ n, (J, n) ∈ S
    · obtain ⟨n, hn⟩ := h
      exact mem_iUnion.2 ⟨n + 1, hn⟩
    · exact mem_iUnion.2 ⟨0, not_exists.1 h⟩
  · cases m with
    | zero =>
      refine (aemeasurable_const (b := z₀)).congr ?_
      refine (ae_restrict_iff'₀ hr).2 ?_
      filter_upwards [hk0] with J h1 h2 using (h1 h2).symm
    | succ n =>
      refine (hH'.comp (emb n).measurable).aemeasurable.congr ?_
      refine (ae_restrict_iff'₀ (section_null hS n)).2 ?_
      filter_upwards [hk, he'] with J h1 h2 h3
      show H' (J, n) = k J
      rw [h1 n h3, h2 n h3]

/-- The sum over the walls of `S`. -/
theorem sel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {H : AuxiliaryField × ℕ → E}
    (hH : AEMeasurable H (ct.restrict S)) (hfin : ct S < ∞) {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C)
    (huni : ∀ᵐ J ∂auxiliaryLaw, ∀ n n', (J, n) ∈ S → (J, n') ∈ S → n = n')
    {k : AuxiliaryField → E} (hk : ∀ᵐ J ∂auxiliaryLaw, ∀ n, (J, n) ∈ S → k J = H (J, n))
    (hk0 : ∀ᵐ J ∂auxiliaryLaw, (∀ n, (J, n) ∉ S) → k J = 0) :
    ∫ x in S, H x ∂ct = ∫ J, k J ∂auxiliaryLaw := by
  have hkm := sel_aem hS hH hk hk0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.choice (by infer_instance), 0))
  have hkb : ∀ᵐ J ∂auxiliaryLaw, ‖k J‖ ≤ C := by
    filter_upwards [hk, hk0] with J h1 h2
    by_cases h : ∃ n, (J, n) ∈ S
    · obtain ⟨n, hn⟩ := h
      rw [h1 n hn]; exact hC _
    · rw [h2 (not_exists.1 h), norm_zero]; exact hC0
  have ik : Integrable k auxiliaryLaw := Integrable.of_bound hkm.aestronglyMeasurable C hkb
  have hfin' : IsFiniteMeasure (ct.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have iH : Integrable (S.indicator H) ct :=
    IntegrableOn.integrable_indicator₀ (Integrable.of_bound hH.aestronglyMeasurable C (ae_of_all _ hC)) hS
  rw [← integral_indicator₀ hS]
  have s1 := hasSum_integral_measure (show Integrable (S.indicator H) (Measure.sum fun n : ℕ =>
    auxiliaryLaw.map fun J => (J, n)) from iH)
  have s2 := hasSum_integral_iUnion_ae (μ := auxiliaryLaw) (s := fun n : ℕ => {J : AuxiliaryField | (J, n) ∈ S})
    (section_null hS) (fun n m hnm => by
      refine measure_mono_null_ae (t := ∅) ?_ measure_empty
      filter_upwards [huni] with J hJ h
      exact hnm (hJ n m h.1 h.2)) ik.integrableOn
  have e : ∀ n : ℕ, ∫ x, S.indicator H x ∂(auxiliaryLaw.map fun J => (J, n)) =
      ∫ J in {J : AuxiliaryField | (J, n) ∈ S}, k J ∂auxiliaryLaw := fun n => by
    rw [(emb n).integral_map, ← integral_indicator₀ (section_null hS n)]
    refine integral_congr_ae ?_
    filter_upwards [hk] with J h1
    by_cases h : (J, n) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show J ∈ {J : AuxiliaryField | (J, n) ∈ S} from h), h1 n h]
    · rw [indicator_of_notMem h, indicator_of_notMem (show J ∉ {J : AuxiliaryField | (J, n) ∈ S} from h)]
  simp only [e] at s1
  refine (s1.unique s2).trans ?_
  rw [← integral_indicator₀ (NullMeasurableSet.iUnion (section_null hS))]
  refine integral_congr_ae ?_
  filter_upwards [hk0] with J h1
  by_cases h : J ∈ ⋃ n : ℕ, {J : AuxiliaryField | (J, n) ∈ S}
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, h1 fun n hn => h (mem_iUnion.2 ⟨n, hn⟩)]

/-- **The exterior bound for one wall per field.** -/
theorem piece_bound {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty) (hfin : ct S < ∞)
    {G : Set AuxiliaryField} (hG : ∀ᵐ J ∂auxiliaryLaw, J ∈ G)
    (huni : ∀ J ∈ G, ∀ n n', (J, n) ∈ S → (J, n') ∈ S → n = n')
    {F : AuxiliaryField × ℕ → ℂ} (hF : AEMeasurable F (ct.restrict S)) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    {ℓ : AuxiliaryField × ℕ → PlaneField} (hℓ : AEMeasurable ℓ (ct.restrict S))
    (hlift : ∀ J ∈ G, ∀ n, (J, n) ∈ S → reduceField commonPeriod (ℓ (J, n)) = J)
    (hloc : ∀ J ∈ G, ∀ J' ∈ G, localField U J = localField U J' → ∀ n, (J, n) ∈ S →
      ∃ n', (J', n') ∈ S ∧ F (J, n) = F (J', n') ∧
        ∀ χ : PlaneTest, tsupport χ ⊆ points U → ℓ (J, n) χ = ℓ (J', n') χ)
    (φ : PlaneTest) :
    ‖∫ x in S, F x * cis (ℓ x φ) ∂ct‖ ≤
      Real.exp (-(cutVar B φ) / 2) * ∫ x in S, ‖F x‖ ∂ct := by
  let N : AuxiliaryField → ℕ := fun J => if h : ∃ n, (J, n) ∈ S then h.choose else 0
  have hN : ∀ J ∈ G, ∀ n, (J, n) ∈ S → N J = n := fun J hJ n hn => by
    have h : ∃ n, (J, n) ∈ S := ⟨n, hn⟩
    simp only [N, h, dite_true]
    exact huni J hJ _ _ h.choose_spec hn
  let f : AuxiliaryField → ℂ := fun J => if ∃ n, (J, n) ∈ S then F (J, N J) else 0
  let l : AuxiliaryField → PlaneField := fun J => if ∃ n, (J, n) ∈ S then ℓ (J, N J) else 0
  have hf : ∀ J ∈ G, ∀ n, (J, n) ∈ S → f J = F (J, n) := fun J hJ n hn => by
    show (if _ then _ else _) = _
    rw [ite_eq_left ⟨n, hn⟩, hN J hJ n hn]
  have hf0 : ∀ J, (∀ n, (J, n) ∉ S) → f J = 0 := fun J h => ite_eq_right (not_exists.2 h)
  have hl : ∀ J ∈ G, ∀ n, (J, n) ∈ S → l J = ℓ (J, n) := fun J hJ n hn => by
    show (if _ then _ else _) = _
    rw [ite_eq_left ⟨n, hn⟩, hN J hJ n hn]
  have hl0 : ∀ J, (∀ n, (J, n) ∉ S) → l J = 0 := fun J h => ite_eq_right (not_exists.2 h)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.choice (by infer_instance), 0))
  have hfb : ∀ J, ‖f J‖ ≤ C := fun J => by
    show ‖if _ then _ else _‖ ≤ C
    split_ifs
    · exact hC _
    · rw [norm_zero]; exact hC0
  have mf := sel_aem hS hF (hG.mono hf) (ae_of_all _ hf0)
  have ml := sel_aem hS hℓ (hG.mono hl) (ae_of_all _ hl0)
  have hne : ∀ J, f J ≠ 0 → ∃ n, (J, n) ∈ S := fun J h => by
    by_contra hn
    exact h (hf0 J (not_exists.1 hn))
  have key := exterior_bound hB hBU hU mf.aestronglyMeasurable ml (ae_of_all _ hfb) hG
    (fun J hJ h => by
      obtain ⟨n, hn⟩ := hne J h
      rw [hl J hJ n hn]; exact hlift J hJ n hn)
    (fun J hJ J' hJ' he => by
      by_cases h : ∃ n, (J, n) ∈ S
      · obtain ⟨n, hn⟩ := h
        obtain ⟨n', hn', a, b⟩ := hloc J hJ J' hJ' he n hn
        rw [hf J hJ n hn, hf J' hJ' n' hn', hl J hJ n hn, hl J' hJ' n' hn']
        exact ⟨a, fun _ => b⟩
      · have h' : ¬ ∃ n, (J', n) ∈ S := fun ⟨n, hn⟩ => h <| by
          obtain ⟨n', hn', -⟩ := hloc J' hJ' J hJ he.symm n hn
          exact ⟨n', hn'⟩
        rw [hf0 J (not_exists.1 h), hf0 J' (not_exists.1 h')]
        exact ⟨rfl, fun h0 => (h0 rfl).elim⟩) φ
  have mφ : Measurable fun h : PlaneField => cis (h φ) := measurable_cis.comp (GFFInv.measurable_pair φ)
  have e1 := sel_integral hS (H := fun x => F x * cis (ℓ x φ)) (hF.mul (mφ.comp_aemeasurable hℓ)) hfin
    (C := C) (fun x => by rw [norm_mul, norm_cis, mul_one]; exact hC x) (hG.mono huni)
    (k := fun J => f J * cis (l J φ)) (hG.mono fun J hJ n hn => by
      show f J * cis (l J φ) = _
      rw [hf J hJ n hn, hl J hJ n hn])
    (ae_of_all _ fun J h => by show f J * cis (l J φ) = 0; rw [hf0 J h, zero_mul])
  have e2 := sel_integral hS (H := fun x => ‖F x‖) hF.norm hfin
    (C := C) (fun x => by rw [norm_norm]; exact hC x) (hG.mono huni)
    (k := fun J => ‖f J‖) (hG.mono fun J hJ n hn => by
      show ‖f J‖ = _
      rw [hf J hJ n hn])
    (ae_of_all _ fun J h => by show ‖f J‖ = 0; rw [hf0 J h, norm_zero])
  rw [e1, e2]
  exact key

end CriticalFK.P209
