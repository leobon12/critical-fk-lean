import CriticalFK.P465Layer
import CriticalFK.P475Cells
import CriticalFK.P211Shift
import CriticalFK.P231Dil
import CriticalFK.P201Loops
import CriticalFK.P201Back
import IGBlueprint.Lib.N79_1FstHgt
import CriticalFK.P230Valid

/-! P1864: **the signed cells of the two-valued layer determine the exploration**, without measurability and without the numbers of the cells: off a
null set two fields on the disk with the same cells and the same labels minus the constant have the same exploration, also for two different
constants. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10
open P475 (tv Cells)
open S44 (levelLaw signedExploration GoodMarks)

theorem hTV : P201.TV := ⟨P201.U6_1a_new.1, P201.U6_1a_new.2.1⟩
theorem disk_bdd : Bornology.IsBounded (points dWin) := round_isJordanWindow.2
theorem disk_dir : IsDirichletDomain dWin := P201.jordan_dir round_isJordanWindow
theorem disk_adm : LQGMetric.ZBAdmissible dWin := P202.admissible_of_dirichlet disk_dir
instance level_prob (c : ℝ) : IsProbabilityMeasure (levelLaw c) := P201.gff_prob disk_bdd c

theorem tv_map (c : ℝ) : TwoValuedMap dWin c (2 * heightGap) (2 * heightGap) (tv dWin c) :=
  (hTV.2 dWin disk_dir c _ _ (by linarith [P201.gap_pos]) (by linarith [P201.gap_pos]) (by linarith [P201.gap_pos])).1

theorem tv_isRev (c : ℝ) : P201.IsRev dWin (levelLaw c) {c - 2 * heightGap, c + 2 * heightGap} (tv dWin c) := P201.tv_rev disk_bdd (tv_map c)

/-- The normal form is a version. -/
theorem nrm_isRev (c : ℝ) : P201.IsRev dWin (levelLaw c) {c - 2 * heightGap, c + 2 * heightGap} fun J => P201.nrm dWin (tv dWin c J) := by
  have h := tv_isRev c
  have mn := P201.meas_nrmU dWin
  refine ⟨mn.comp h.meas, h.reg, ?_, fun C hC φ => ?_⟩
  · filter_upwards [h.lab] with J hJ n hn
    rw [P201.nrm_label (A := tv dWin c J) ((P201.cellIndex_iff _ _ _).2 hn)]; exact hJ n hn
  · have := h.ident _ (mn hC) φ
    simp only [P201.nrm_mean, P201.off_nrm]
    exact this

theorem label_event (c : ℝ) {C : Set Layer} (hC : MeasurableSet C) : ∃ C' : Set Layer, ∀ᵐ J ∂levelLaw c,
    tv dWin c J ∈ C ↔ P201.nrm dWin (tv dWin c J) ∈ C' := by
  have hg := P201.gap_pos
  have a1 := abs_nonneg c
  have a2 := le_abs_self c
  have a3 := neg_abs_le c
  have hB : 0 ≤ |c| + 2 * heightGap := by positivity
  have hS : ∀ s ∈ ({c - 2 * heightGap, c + 2 * heightGap} : Set ℝ), |s| ≤ |c| + 2 * heightGap := by
    rintro s (rfl | rfl) <;> rw [abs_le] <;> constructor <;> linarith
  have h1 := tv_isRev c
  have h2 := nrm_isRev c
  obtain ⟨K1, k1, j1, c1⟩ := P201.exists_kernel disk_bdd measurable_id h1.meas (P201.presc_layer disk_bdd hB) (h1.idt hB hS)
  obtain ⟨K2, k2, j2, c2⟩ := P201.exists_kernel disk_bdd measurable_id h2.meas (P201.presc_layer disk_bdd hB) (h2.idt hB hS)
  refine ⟨{A | K2 A (tv dWin c ⁻¹' C) = 1}, ?_⟩
  filter_upwards [P465.kernel_event h1.meas j1 hC, ae_of_ae_map h1.meas.aemeasurable c1, ae_of_ae_map h2.meas.aemeasurable c2] with J h3 h4 h5
  have e : K1 (tv dWin c J) = K2 (P201.nrm dWin (tv dWin c J)) := by
    refine Lib.N37_4Fin.law_ext fun φ => ?_
    rw [h4 φ, h5 φ]
    simp only [P201.nrm_mean, P201.off_nrm]
  constructor
  · intro hx
    show K2 _ _ = 1
    rw [← e]; exact h3.1 hx
  · intro hx
    by_contra hn
    have h6 : K2 (P201.nrm dWin (tv dWin c J)) (tv dWin c ⁻¹' C) = 1 := hx
    rw [← e, h3.2 hn] at h6
    exact zero_ne_one h6

/-- The labels at the numbers which are no names of cells are determined, too. -/
theorem exists_labels (c : ℝ) : ∃ N : Set (Fld dWin), (∀ᵐ J ∂levelLaw c, J ∈ N) ∧ ∀ J ∈ N, ∀ J' ∈ N,
    P201.nrm dWin (tv dWin c J) = P201.nrm dWin (tv dWin c J') → tv dWin c J = tv dWin c J' := by
  have h := fun (n : ℕ) (q : ℚ) => label_event c (C := {A : Layer | A.label n < q}) (P201.meas_lab n measurableSet_Iio)
  choose C' hC' using h
  refine ⟨{J | ∀ n (q : ℚ), tv dWin c J ∈ {A : Layer | A.label n < q} ↔ P201.nrm dWin (tv dWin c J) ∈ C' n q},
    ae_all_iff.2 fun n => ae_all_iff.2 fun q => hC' n q, fun J hJ J' hJ' e => ?_⟩
  refine P201.layer_ext (congrArg Layer.trace e : _) (funext fun n => ?_)
  have key : ∀ q : ℚ, (tv dWin c J).label n < q ↔ (tv dWin c J').label n < q := fun q => by
    have a := hJ n q
    have b := hJ' n q
    rw [e] at a
    exact a.trans b.symm
  rcases lt_trichotomy ((tv dWin c J).label n) ((tv dWin c J').label n) with h | h | h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact absurd ((key q).1 h1) (not_lt.2 h2.le)
  · exact h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact absurd ((key q).2 h1) (not_lt.2 h2.le)

/-! ### Cells with labels minus the constant -/

/-- The cells of the layer; labels count from the constant. -/
def Show (c : ℝ) (J : Fld dWin) : Set (Set ℂ × ℝ) := (fun q => (q.1, q.2 - c)) '' Cells dWin (tv dWin c J)

theorem mem_show {c : ℝ} {J : Fld dWin} {q : Set ℂ × ℝ} : q ∈ Show c J ↔
    ∃ n, CellIndex dWin (tv dWin c J) n ∧ q = (points (cell dWin (tv dWin c J) n), (tv dWin c J).label n - c) := by
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩

theorem union_cells {A : Layer} (h : ValidLayer dWin A) : ⋃ n ∈ {n | CellIndex dWin A n}, points (cell dWin A n) = points dWin \ A.trace := by
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨n, -, hz⟩
    rw [← P202.points_offL]; exact P202.cell_le _ _ _ hz
  · intro hz
    obtain ⟨n, hn⟩ := h.2.2.2.1 z hz
    exact ⟨n, P202.index_of_mem hn, hn⟩

/-- **The cells determine the normal form.** -/
theorem nrm_of_show {c : ℝ} {J J' : Fld dWin} (hv : ValidLayer dWin (tv dWin c J)) (hv' : ValidLayer dWin (tv dWin c J')) (e : Show c J = Show c J') :
    P201.nrm dWin (tv dWin c J) = P201.nrm dWin (tv dWin c J') := by
  set A := tv dWin c J with hA
  set B := tv dWin c J' with hB
  have fwd : ∀ n, CellIndex dWin A n → ∃ m, CellIndex dWin B m ∧ points (cell dWin A n) = points (cell dWin B m) ∧ A.label n = B.label m := by
    intro n hn
    obtain ⟨m, hm, h1⟩ := mem_show.1 (e ▸ mem_show.2 ⟨n, hn, rfl⟩ : _ ∈ Show c J')
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact ⟨m, hm, h2, by have h3 : A.label n - c = B.label m - c := h3; linarith⟩
  have bwd : ∀ n, CellIndex dWin B n → ∃ m, CellIndex dWin A m ∧ points (cell dWin B n) = points (cell dWin A m) := by
    intro n hn
    obtain ⟨m, hm, h1⟩ := mem_show.1 (e ▸ mem_show.2 ⟨n, hn, rfl⟩ : _ ∈ Show c J)
    exact ⟨m, hm, congrArg Prod.fst h1⟩
  have hoff : points dWin \ A.trace = points dWin \ B.trace := by
    rw [← union_cells hv, ← union_cells hv']
    ext z
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, hz⟩
      obtain ⟨m, hm, h1, -⟩ := fwd n hn
      exact ⟨m, hm, h1 ▸ hz⟩
    · rintro ⟨n, hn, hz⟩
      obtain ⟨m, hm, h1⟩ := bwd n hn
      exact ⟨m, hm, h1 ▸ hz⟩
  have half : ∀ {A B : Layer}, ValidLayer dWin A → ValidLayer dWin B → points dWin \ A.trace = points dWin \ B.trace → A.trace ⊆ B.trace := by
    intro A B hA hB h z hz
    by_contra hn
    by_cases hD : z ∈ points dWin
    · have : z ∈ points dWin \ A.trace := h ▸ ⟨hD, hn⟩
      exact this.2 hz
    · refine hn (hB.1 ?_)
      rw [show frontier (points dWin) = closure (points dWin) \ points dWin from dWin.isOpen.frontier_eq]; exact ⟨hA.2.1 hz, hD⟩
  have ht : A.trace = B.trace := Subset.antisymm (half hv hv' hoff) (half hv' hv hoff.symm)
  refine P201.nrm_eq ht fun n hn => ?_
  obtain ⟨m, hm, h1, h2⟩ := fwd n hn
  have hn' := (P201.cellIndex_congr ht n).1 hn
  have ec : points (cell dWin A n) = points (cell dWin B n) := by
    rw [P202.points_cell hn, P202.points_cell hn']; show connectedComponentIn (points dWin \ A.trace) _ = connectedComponentIn (points dWin \ B.trace) _; rw [ht]
  have hz : rationalPoint n ∈ points (cell dWin B n) := P211.cell_nonempty hn'
  rw [h2, P202.cell_unique hz (by rw [← h1, ec]; exact hz)]

/-! ### The exploration -/

/-- Constant 0. -/
theorem exists_det0 (hl : S44.Q13_layer) {x y : ℂ} (h : GoodMarks x y) : ∃ N : Set (Fld dWin), (∀ᵐ J ∂levelLaw 0, J ∈ N) ∧ ∀ J ∈ N, ∀ J' ∈ N,
    Show 0 J = Show 0 J' → signedExploration 0 x y J = signedExploration 0 x y J' := by
  obtain ⟨N, h1, h2⟩ := exists_labels 0
  obtain ⟨G, -, hG⟩ := hl 0 x y h
  have h3 : ∀ᵐ J ∂levelLaw 0, ValidLayer dWin (tv dWin 0 J) := (P212.map_spec (tv_map 0)).1.mono fun J h => h.1
  refine ⟨{J | (J ∈ N ∧ signedExploration 0 x y J = G (tv dWin 0 J)) ∧ ValidLayer dWin (tv dWin 0 J)}, (h1.and hG).and h3, fun J hJ J' hJ' e => ?_⟩
  rw [hJ.1.2, hJ'.1.2, h2 J hJ.1.1 J' hJ'.1.1 (nrm_of_show hJ.2 hJ'.2 e)]

/-- The shift of the constant. -/
theorem show_shift (c : ℝ) : ∀ᵐ J ∂levelLaw c, Show 0 (shift J (-c)) = Show c J := by
  have hu := (hTV.2 dWin disk_dir c (2 * heightGap) (2 * heightGap) (by linarith [P201.gap_pos]) (by linarith [P201.gap_pos]) (by linarith [P201.gap_pos])).2 _
    (by have := (P211.up_map disk_adm (m := 0) (a := 2 * heightGap) c (tv_map 0)).2; rwa [zero_add] at this)
  have hG : Measurable fun T : Fld dWin => P211.upL c (tv dWin 0 (shift T (-c))) :=
    (P211.measurable_upL _).comp ((tv_map 0).1.comp (P211.meas_shift _))
  filter_upwards [ae_of_ae_map (measurable_id.prodMk hG).aemeasurable hu] with J hJ
  obtain ⟨h1, h2⟩ := hJ
  have h1 : (tv dWin c J).trace = (tv dWin 0 (shift J (-c))).trace := h1.symm
  have ec : ∀ n, CellIndex dWin (tv dWin 0 (shift J (-c))) n ↔ CellIndex dWin (tv dWin c J) n := fun n => (P201.cellIndex_congr h1 n).symm
  have ep : ∀ n, CellIndex dWin (tv dWin 0 (shift J (-c))) n → points (cell dWin (tv dWin 0 (shift J (-c))) n) = points (cell dWin (tv dWin c J) n) :=
    fun n hn => by rw [P202.points_cell hn, P202.points_cell ((ec n).1 hn)]; show connectedComponentIn (points dWin \ (tv dWin 0 (shift J (-c))).trace) _ = connectedComponentIn (points dWin \ (tv dWin c J).trace) _; rw [h1]
  have el : ∀ n, CellIndex dWin (tv dWin 0 (shift J (-c))) n → (tv dWin 0 (shift J (-c))).label n - 0 = (tv dWin c J).label n - c := fun n hn => by
    have h3 : (tv dWin 0 (shift J (-c))).label n + c = (tv dWin c J).label n := h2 n hn
    linarith
  ext q
  rw [mem_show, mem_show]
  exact ⟨fun ⟨n, hn, e⟩ => ⟨n, (ec n).1 hn, by rw [e, ep n hn, el n hn]⟩, fun ⟨n, hn, e⟩ => ⟨n, (ec n).2 hn, by
    rw [e, ep n ((ec n).2 hn), el n ((ec n).2 hn)]⟩⟩

theorem chord_shift {x y : ℂ} (h : GoodMarks x y) (c : ℝ) (J : Fld dWin) :
    S44.chordField c x y J = S44.chordField 0 x y (shift J (-c)) := by
  have cf := P231.mo_conf h
  rw [P231.chord_eq c h, P231.chord_eq 0 h, neg_zero, IGBlueprint.Lib.N21_2.pullAdd_shift_window cf.diff cf.inj cf.maps continuousOn_const]
  exact IGBlueprint.Lib.N79_1Fst.pullAdd_const cf.diff cf.inj cf.maps continuousOn_const (-c) (fun _ => (zero_add _).symm) J

/-- **The signed cells determine the exploration.** The set for the constant c depends only on c. -/
theorem exists_det (hl : S44.Q13_layer) {x y : ℂ} (h : GoodMarks x y) : ∃ N : ℝ → Set (Fld dWin), (∀ c, MeasurableSet (N c)) ∧
    (∀ c, ∀ᵐ J ∂levelLaw c, J ∈ N c) ∧ ∀ c c', ∀ J ∈ N c, ∀ J' ∈ N c', Show c J = Show c' J' →
      S44.crit (S44.chordField c x y J) = S44.crit (S44.chordField c' x y J') := by
  obtain ⟨N, h1, h2⟩ := exists_det0 hl h
  have h3 : ∀ c, ∀ᵐ J ∂levelLaw c, shift J (-c) ∈ N ∧ Show 0 (shift J (-c)) = Show c J := fun c => by
    refine Filter.Eventually.and ?_ (show_shift c)
    have e := P211.gff_up disk_adm c (-c)
    rw [add_neg_cancel] at e
    refine ae_of_ae_map (P211.meas_shift _).aemeasurable (?_ : ∀ᵐ J ∂(levelLaw c).map fun T => shift T (-c), J ∈ N)
    rw [e]; exact h1
  choose G g1 g2 g3 using fun c => P465.exists_core (h3 c)
  refine ⟨G, g1, g2, fun c c' J hJ J' hJ' e => ?_⟩
  obtain ⟨a1, a2⟩ := g3 c J hJ
  obtain ⟨b1, b2⟩ := g3 c' J' hJ'
  have := h2 _ a1 _ b1 (a2.trans (e.trans b2.symm))
  rw [chord_shift h, chord_shift h c', ← S44.geometry_eq _ _ _ _ h, ← S44.geometry_eq _ _ _ _ h, this]

end CriticalFK.P1864
