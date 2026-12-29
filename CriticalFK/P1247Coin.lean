import CriticalFK.P1247Domain
import CriticalFK.P202Measurable
import CriticalFK.P38HeightTree
import CriticalFK.P203CountableFairLaw

/-! P1247: the joint law of the closed set and ALL labels does not see the reversal of one label. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10

/-- The height of a label. -/
def ht (c : ℝ) (s : Bool) : ℝ := c + (if s then 2 else -2) * heightGap

theorem ht_ne (c : ℝ) : ht c true ≠ ht c false := by
  have := heightGap_pos
  simp only [ht, ite_true, Bool.false_eq_true, ite_false]
  intro h; linarith

/-- The labels at the cells; `false` at numbers which are not cells. -/
def sg (U : Window) (c : ℝ) (A : Layer) (k : ℕ) : Bool :=
  decide (CellIndex U A k ∧ A.label k = ht c true)

/-- Events which look only at the closed set. -/
def OnTrace (B : Set Layer) : Prop :=
  MeasurableSet B ∧ ∀ A A' : Layer, A.trace = A'.trace → (A ∈ B ↔ A' ∈ B)

theorem OnTrace.inter {B B' : Set Layer} (h : OnTrace B) (h' : OnTrace B') : OnTrace (B ∩ B') :=
  ⟨h.1.inter h'.1, fun A A' e => and_congr (h.2 A A' e) (h'.2 A A' e)⟩

theorem OnTrace.compl {B : Set Layer} (h : OnTrace B) : OnTrace Bᶜ :=
  ⟨h.1.compl, fun A A' e => not_congr (h.2 A A' e)⟩

theorem measurable_index (U : Window) (k : ℕ) : MeasurableSet {A : Layer | CellIndex U A k} :=
  (measurable_const.prodMk measurable_id : Measurable fun A : Layer => (U, A))
    (P202.measurableSet_cellIndex k)

theorem onTrace_index (U : Window) (k : ℕ) : OnTrace {A : Layer | CellIndex U A k} :=
  ⟨measurable_index U k, fun _ _ e => P38.cellIndex_of_trace_eq U e k⟩

theorem measurable_label_eq (k : ℕ) (x : ℝ) : MeasurableSet {A : Layer | A.label k = x} :=
  measurableSet_eq_fun (P202.measurable_label_apply k) measurable_const

variable {U : Window} {c : ℝ}

/-- `FairLabels` for a finite set of cells. -/
theorem fair_finset (hf : S43.FairLabels U c) (G : Finset ℕ) {B : Set Layer} (hB : OnTrace B)
    (hc : ∀ A ∈ B, ∀ k ∈ G, CellIndex U A k) (ε : ℕ → Bool) :
    S43.signedLayerLaw U c {A | A ∈ B ∧ ∀ k ∈ G, A.label k = ht c (ε k)} =
      (1 / 2 : ℝ≥0∞) ^ G.card * S43.signedLayerLaw U c B := by
  let e : G ≃ Fin G.card := G.equivFin
  have h := hf G.card (fun k => (e.symm k : ℕ)) (Subtype.val_injective.comp e.symm.injective)
    B hB.1 hB.2 (fun A hA k => hc A hA _ (e.symm k).2) (fun k => ε (e.symm k))
  rw [← h]
  congr 1
  ext A
  refine and_congr_right fun _ => ⟨fun h' k => h' _ (e.symm k).2, fun h' k hk => ?_⟩
  have := h' (e ⟨k, hk⟩)
  simpa only [e.symm_apply_apply, ht] using this

/-- Reversal of the label at `i`, with the labels at `G` prescribed and the readout at `F`. -/
theorem flip_count (hf : S43.FairLabels U c)
    (hl : ∀ᵐ A ∂S43.signedLayerLaw U c, ∀ n, CellIndex U A n →
      A.label n = ht c false ∨ A.label n = ht c true) {i : ℕ} (ε : ℕ → Bool) (F : Finset ℕ) :
    i ∉ F → ∀ G : Finset ℕ, i ∉ G → Disjoint G F → ∀ B : Set Layer, OnTrace B →
      (∀ A ∈ B, CellIndex U A i ∧ ∀ k ∈ G, CellIndex U A k) → ∀ s : Bool,
      S43.signedLayerLaw U c {A | A ∈ B ∧ A.label i = ht c s ∧ (∀ k ∈ G, A.label k = ht c (ε k)) ∧
        ∀ k ∈ F, sg U c A k = ε k} =
      S43.signedLayerLaw U c {A | A ∈ B ∧ A.label i = ht c (!s) ∧
        (∀ k ∈ G, A.label k = ht c (ε k)) ∧ ∀ k ∈ F, sg U c A k = ε k} := by
  induction F using Finset.induction_on with
  | empty =>
    intro _ G hG _ B hB hc s
    have key : ∀ s : Bool, S43.signedLayerLaw U c {A | A ∈ B ∧ A.label i = ht c s ∧
        (∀ k ∈ G, A.label k = ht c (ε k)) ∧ ∀ k ∈ (∅ : Finset ℕ), sg U c A k = ε k} =
        (1 / 2 : ℝ≥0∞) ^ (insert i G).card * S43.signedLayerLaw U c B := by
      intro s
      rw [← fair_finset hf (insert i G) hB (fun A hA k hk => ?_) (Function.update ε i s)]
      · congr 1
        ext A
        refine and_congr_right fun _ => ?_
        simp only [Finset.mem_insert, forall_eq_or_imp, Function.update_self,
          Finset.notMem_empty, false_imp_iff, implies_true, and_true]
        refine and_congr_right fun _ => forall₂_congr fun k hk => ?_
        rw [Function.update_of_ne (show k ≠ i from fun h => hG (h ▸ hk))]
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact (hc A hA).1
        · exact (hc A hA).2 k hk
    rw [key, key]
  | insert k F hk ih =>
    intro hi G hG hGF B hB hc s
    have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hiF : i ∉ F := fun h => hi (Finset.mem_insert_of_mem h)
    have hkG : k ∉ G := fun h => (Finset.disjoint_left.1 hGF h) (Finset.mem_insert_self _ _)
    have hGF' : Disjoint G F := hGF.mono_right (Finset.subset_insert _ _)
    -- split by whether `k` is a cell
    have split : ∀ s : Bool, S43.signedLayerLaw U c {A | A ∈ B ∧ A.label i = ht c s ∧
        (∀ k ∈ G, A.label k = ht c (ε k)) ∧ ∀ j ∈ insert k F, sg U c A j = ε j} =
        S43.signedLayerLaw U c {A | A ∈ B ∩ {A | CellIndex U A k} ∧ A.label i = ht c s ∧
          (∀ j ∈ insert k G, A.label j = ht c (ε j)) ∧ ∀ j ∈ F, sg U c A j = ε j} +
        if ε k = false then S43.signedLayerLaw U c {A | A ∈ B ∩ {A | CellIndex U A k}ᶜ ∧
          A.label i = ht c s ∧ (∀ j ∈ G, A.label j = ht c (ε j)) ∧
            ∀ j ∈ F, sg U c A j = ε j} else 0 := by
      intro s
      rw [← measure_inter_add_sdiff _ (measurable_index U k)]
      congr 1
      · refine measure_congr ?_
        filter_upwards [hl] with A hA
        refine propext ?_
        change (_ ∧ _) ∧ _ ↔ _
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
        have hs : CellIndex U A k → (sg U c A k = ε k ↔ A.label k = ht c (ε k)) := by
          intro hck
          rcases hA k hck with h | h
          · cases hε : ε k <;> simp [sg, hck, h, (ht_ne c).symm]
          · cases hε : ε k <;> simp [sg, hck, h, ht_ne c]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
          exact ⟨⟨h1, h6⟩, h2, ⟨(hs h6).1 h4, h3⟩, h5⟩
        · rintro ⟨⟨h1, h6⟩, h2, ⟨h4, h3⟩, h5⟩
          exact ⟨⟨h1, h2, h3, (hs h6).2 h4, h5⟩, h6⟩
      · have hn : ∀ A : Layer, ¬ CellIndex U A k → sg U c A k = false := fun A h => by
          simp [sg, h]
        by_cases hε : ε k = false
        · rw [ite_eq_left hε]
          congr 1
          ext A
          simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Finset.mem_insert,
            forall_eq_or_imp]
          constructor
          · rintro ⟨⟨h1, h2, h3, -, h5⟩, h6⟩
            exact ⟨⟨h1, h6⟩, h2, h3, h5⟩
          · rintro ⟨⟨h1, h6⟩, h2, h3, h5⟩
            exact ⟨⟨h1, h2, h3, (hn A h6).trans hε.symm, h5⟩, h6⟩
        · rw [ite_eq_right hε]
          refine measure_mono_null (fun A hA => ?_) measure_empty
          exact hε ((hA.1.2.2.2 k (Finset.mem_insert_self _ _)).symm.trans (hn A hA.2))
    rw [split s, split !s]
    congr 1
    · refine ih hiF (insert k G) (by simp [hik, hG]) ?_ _ (hB.inter (onTrace_index U k)) ?_ s
      · rw [Finset.disjoint_insert_left]; exact ⟨hk, hGF'⟩
      · intro A hA
        refine ⟨(hc A hA.1).1, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hA.2
        · exact (hc A hA.1).2 j hj
    · by_cases hε : ε k = false
      · rw [ite_eq_left hε, ite_eq_left hε]
        exact ih hiF G hG hGF' _ (hB.inter (onTrace_index U k).compl)
          (fun A hA => hc A hA.1) s
      · rw [ite_eq_right hε, ite_eq_right hε]

end CriticalFK.P1247
