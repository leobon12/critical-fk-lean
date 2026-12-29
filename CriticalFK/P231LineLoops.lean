import CriticalFK.P231AllScale
import CriticalFK.P212Invariance
import CriticalFK.S10Checks
import CriticalFK.P100Child
import CriticalFK.P210Types
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsMap
import IGBlueprint.Lib.N72_7FinFplFix
import IGBlueprint.Lib.N5_3FinField

/-! P231, scaling of the exploration, first part: for each factor, almost surely, the trunk of the dilated field is the dilated trunk, and the
loops of the dilated field are the dilated loops with the same labels. The first is the covariance of the paired law, the second the
uniqueness of the two-valued sets (method of `P212.trace_push`, here with the labels). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S10
open S04 (DiskAut autMap)

theorem lineWord_dil (a : ℝ) : Lib.N61_1.wdil a (Word.adjacent (-1) (-1)) = Word.adjacent (-1) (-1) := by
  simp [Lib.N61_1.wdil, Word.adjacent]

theorem lineWord_field : (Word.adjacent (-1) (-1)).field 4 = S44.zeroLaw := P210.Ty.word_field (τ := .root) trivial

theorem dil_eq {ρ : ℝ} (hρ : 0 < ρ) (h : HField) :
    dil ρ h = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hρ) h :=
  (Lib.N5_3Fin.dilField_pull hρ (inv_pos.2 hρ) h).symm

/-- The law of the field is invariant. -/
theorem dil_law {ρ : ℝ} (hρ : 0 < ρ) : S44.zeroLaw.map (dil ρ) = S44.zeroLaw := by
  have h := (Lib.N72_7Fin.Fpl.graph_dil (k := 4) (by norm_num) (P210.Ty.word_legal .root).1 (inv_pos.2 hρ)).1
  change ((Word.adjacent (-1) (-1)).field 4).map _ = (Lib.N61_1.wdil _ (Word.adjacent (-1) (-1))).field 4 at h
  rw [lineWord_dil, lineWord_field] at h
  rw [show dil ρ = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hρ) from funext (dil_eq hρ)]
  exact h

theorem measurable_dil {ρ : ℝ} (hρ : 0 < ρ) : Measurable (dil ρ) := by
  rw [show dil ρ = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 hρ) from funext (dil_eq hρ)]
  exact InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField _

theorem ae_dil {ρ : ℝ} (hρ : 0 < ρ) {p : HField → Prop} (h : ∀ᵐ h ∂S44.zeroLaw, p h) : ∀ᵐ h ∂S44.zeroLaw, p (dil ρ h) := by
  rw [← dil_law hρ] at h
  exact ae_of_ae_map (measurable_dil hρ).aemeasurable h

/-- **The trunk of the dilated field.** -/
theorem ae_line {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ h ∂S44.zeroLaw, S44.line (dil ρ h) = (S44.line h).map (dilation ρ⁻¹) := by
  have h := (Lib.N72_7Fin.Fpl.graph_dil (k := 4) (by norm_num) (P210.Ty.word_legal .root).1 (inv_pos.2 hρ)).2
  change ∀ᵐ f ∂(Word.adjacent (-1) (-1)).field 4, graphPath 4 (Lib.N61_1.wdil _ (Word.adjacent (-1) (-1))) _ =
    (graphPath 4 (Word.adjacent (-1) (-1)) f).map _ at h
  rw [lineWord_dil, lineWord_field] at h
  refine h.mono fun f hf => ?_
  rw [dil_eq hρ]; exact hf

/-! ## The loops -/

/-- An automorphism as a conformal map of the closed disk. -/
theorem jordan_aut (A : DiskAut) : JordanConformalMap (autMap A) dWin := by
  have hc : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := P212.closure_D
  have hle : ∀ {z : ℂ}, z ∈ closure IGBlueprint.D → ‖z‖ ≤ 1 := fun {z} hz => by
    rw [hc] at hz; exact mem_closedBall_zero_iff.1 hz
  have cA := P88.conf_aut A
  have cd := cA.diff
  have ci := cA.inj
  have cm := cA.maps
  have ce : IGBlueprint.D ⊆ autMap A '' IGBlueprint.D := (P100.aut_image_D A).ge
  have ho := dWin.isOpen
  change IsOpen (points dWin) at ho
  rw [P212.pD] at cd ci cm ho
  refine ⟨round_isJordanWindow, cd, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn ho cd ci hz, ?_, ?_, fun z hz w hw e => ?_⟩
  · rw [P212.pD]; exact ⟨cm, ci, ce⟩
  · rw [hc]; exact P88.autMap_cont A
  · rw [← P88.autI_autMap A (hle hz), e, P88.autI_autMap A (hle hw)]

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

end CriticalFK.P231
