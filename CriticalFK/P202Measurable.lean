import CriticalFK.S10DefsRegularity
import IGBlueprint.Lib.N2_3Write
import MoT.S05M2

/-! P202: the cells of a layer are measurable functions of the domain and the layer; the mean of a layer is
measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal Classical

namespace CriticalFK.P202
open S10 MoT.S05M2

theorem measurable_layer_hit {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {A : Layer | (A.trace ∩ O).Nonempty} := by
  refine (le_sup_left : MeasurableSpace.comap Layer.trace planeHitting ≤ _) _ ?_
  exact ⟨{A | (A ∩ O).Nonempty}, MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩, rfl⟩

theorem measurable_label : Measurable Layer.label := by
  exact Measurable.mono (comap_measurable Layer.label) le_sup_right le_rfl

theorem measurable_label_apply (n : ℕ) : Measurable fun A : Layer => A.label n :=
  (measurable_pi_apply n).comp measurable_label

theorem measurable_layer_hit_closedBall (c : ℂ) (r : ℝ) :
    MeasurableSet {A : Layer | (closedBall c r ∩ A.trace).Nonempty} := by
  have e : {A : Layer | (closedBall c r ∩ A.trace).Nonempty} =
      ⋂ n : ℕ, {A : Layer | (A.trace ∩ ball c (r + 1 / ((n : ℝ) + 1))).Nonempty} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨x, hx, hA⟩ n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨x, hA, mem_ball.2 (by have := mem_closedBall.1 hx; linarith)⟩
    · intro h
      have hcl : IsClosed A.trace := A.closed.isClosed
      by_contra hne
      have hd : Disjoint (closedBall c r) A.trace := by
        rw [Set.disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hne
      obtain ⟨y0, hy0, -⟩ := h 0
      obtain ⟨δ, hδ, hdi⟩ := hd.exists_cthickenings (isCompact_closedBall c r) hcl
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      obtain ⟨y, hyA, hyb⟩ := h n
      by_cases hr : 0 ≤ r
      · refine Set.disjoint_left.1 hdi ?_ (self_subset_cthickening _ hyA)
        rw [cthickening_closedBall hδ.le hr]
        rw [mem_ball] at hyb
        rw [mem_closedBall]
        linarith
      · push Not at hr
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 hr)
        obtain ⟨z, -, hz⟩ := h m
        have := (dist_nonneg).trans_lt (mem_ball.1 hz)
        linarith
  rw [e]
  exact MeasurableSet.iInter fun n => measurable_layer_hit isOpen_ball

/-- The open set which is left. -/
def offL (V : Window) (A : Layer) : Window := V ⊓ win A.traceᶜ

theorem points_offL (V : Window) (A : Layer) : points (offL V A) = points V \ A.trace := by
  show points V ∩ points (win A.traceᶜ) = _
  rw [points_win (F := A.trace) A.closed.isClosed]; rfl

theorem measurable_offL : Measurable fun p : Window × Layer => offL p.1 p.2 := by
  have h : Measurable fun A : Layer => win A.traceᶜ :=
    measurable_off_hits (fun A => A.closed.isClosed) fun q r _ => measurable_layer_hit_closedBall _ _
  exact Lib.N2_3.measurable_inf_window.comp (measurable_fst.prodMk (h.comp measurable_snd))

theorem rawCell_eq (V : Window) (A : Layer) (n : ℕ) :
    rawCell V A n = points (cpt (offL V A) (rationalPoint n)) := by
  show connectedComponentIn (points V \ A.trace) _ = connectedComponentIn (points (offL V A)) _
  rw [points_offL]

theorem cellIndex_iff (V : Window) (A : Layer) (n : ℕ) :
    CellIndex V A n ↔ Lead rationalPoint (offL V A) n := by
  unfold CellIndex Lead
  rw [points_offL, rawCell_eq]

theorem cell_eq (V : Window) (A : Layer) (n : ℕ) :
    cell V A n = if CellIndex V A n then cpt (offL V A) (rationalPoint n) else ⊥ := by
  unfold cell
  split_ifs with h
  · rw [rawCell_eq]
    exact TopologicalSpace.Opens.ext ((cpt (offL V A) (rationalPoint n)).isOpen.interior_eq)
  · exact TopologicalSpace.Opens.ext interior_empty

theorem measurableSet_cellIndex (n : ℕ) :
    MeasurableSet {p : Window × Layer | CellIndex p.1 p.2 n} := by
  simp only [cellIndex_iff]
  exact measurable_offL (measurableSet_lead rationalPoint n)

theorem measurable_cell (n : ℕ) : Measurable fun p : Window × Layer => cell p.1 p.2 n := by
  simp only [cell_eq]
  exact Measurable.ite (measurableSet_cellIndex n)
    (measurable_cpt.comp (measurable_offL.prodMk measurable_const)) measurable_const

theorem denseRange_rationalPoint : DenseRange rationalPoint := by
  have h1 : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I := by
    have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
      Complex.equivRealProdCLM.symm.continuous
    have e : (fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) =
        Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
      funext q
      apply Complex.ext <;> simp
    rw [e]; exact h2
  have e : range rationalPoint = range fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Encodable.encode q, by simp [rationalPoint]⟩
  unfold DenseRange
  rw [e]; exact h1

theorem cell_of_index {V : Window} {A : Layer} {n : ℕ} (h : CellIndex V A n) :
    cell V A n = cpt (offL V A) (rationalPoint n) := by rw [cell_eq, ite_eq_left h]

theorem cell_of_not {V : Window} {A : Layer} {n : ℕ} (h : ¬ CellIndex V A n) : cell V A n = ⊥ := by
  rw [cell_eq, ite_eq_right h]

theorem index_of_mem {V : Window} {A : Layer} {n : ℕ} {z : ℂ} (h : z ∈ points (cell V A n)) : CellIndex V A n := by
  by_contra hn
  rw [cell_of_not hn] at h
  exact h

theorem cell_le (V : Window) (A : Layer) (n : ℕ) : cell V A n ≤ offL V A := by
  by_cases h : CellIndex V A n
  · rw [cell_of_index h]; exact cpt_sub _ _
  · rw [cell_of_not h]; exact bot_le

theorem offL_le (V : Window) (A : Layer) : offL V A ≤ V := inf_le_left

theorem cell_le' (V : Window) (A : Layer) (n : ℕ) : cell V A n ≤ V := (cell_le V A n).trans (offL_le V A)

theorem exists_cell {V : Window} {A : Layer} {z : ℂ} (h : z ∈ points V \ A.trace) :
    ∃ n, z ∈ points (cell V A n) := by
  rw [← points_offL] at h
  obtain ⟨n, ⟨h1, h2⟩, -⟩ := existsUnique_lead denseRange_rationalPoint h
  exact ⟨n, by rw [cell_of_index ((cellIndex_iff _ _ _).2 h1)]; exact h2⟩

theorem cell_unique {V : Window} {A : Layer} {z : ℂ} {n m : ℕ} (hn : z ∈ points (cell V A n))
    (hm : z ∈ points (cell V A m)) : n = m := by
  have h : z ∈ points (offL V A) := cell_le V A n hn
  obtain ⟨k, -, hk⟩ := existsUnique_lead denseRange_rationalPoint h
  have key : ∀ {j}, z ∈ points (cell V A j) → j = k := fun {j} hj => by
    have hi := index_of_mem hj
    rw [cell_of_index hi] at hj
    exact hk j ⟨(cellIndex_iff _ _ _).1 hi, hj⟩
  rw [key hn, key hm]

theorem layerMean_of_mem {V : Window} {A : Layer} {z : ℂ} {n : ℕ} (hn : z ∈ points (cell V A n)) :
    layerMean V A z = A.label n := by
  have hex : ∃ n, z ∈ points (cell V A n) := ⟨n, hn⟩
  unfold layerMean cellIndexAt
  rw [ite_eq_left hex, dite_eq_left hex]
  exact congrArg _ (cell_unique (Nat.find_spec hex) hn)

theorem layerMean_of_notMem {V : Window} {A : Layer} {z : ℂ} (h : ∀ n, z ∉ points (cell V A n)) :
    layerMean V A z = 0 := by
  unfold layerMean
  rw [ite_eq_right (by push Not; exact h)]

theorem measurableSet_mem_cell (n : ℕ) :
    MeasurableSet {p : (Window × Layer) × ℂ | p.2 ∈ points (cell p.1.1 p.1.2 n)} :=
  (((measurable_cell n).comp measurable_fst).prodMk measurable_snd) meas_mem

theorem measurable_layerMean : Measurable fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2 := by
  have hf : ∀ p : (Window × Layer) × ℂ, layerMean p.1.1 p.1.2 p.2 =
      ∑' n, {p : (Window × Layer) × ℂ | p.2 ∈ points (cell p.1.1 p.1.2 n)}.indicator
        (fun p => p.1.2.label n) p := by
    intro p
    by_cases h : ∃ n, p.2 ∈ points (cell p.1.1 p.1.2 n)
    · obtain ⟨n, hn⟩ := h
      rw [layerMean_of_mem hn]
      refine Eq.trans ?_ (tsum_eq_single n fun m hm => ?_).symm
      · exact (indicator_of_mem (s := {p : (Window × Layer) × ℂ | p.2 ∈ points (cell p.1.1 p.1.2 n)}) hn
          (fun p => p.1.2.label n)).symm
      · exact indicator_of_notMem (s := {p : (Window × Layer) × ℂ | p.2 ∈ points (cell p.1.1 p.1.2 m)})
          (fun h => hm (cell_unique h hn)) (fun p => p.1.2.label m)
    · push Not at h
      rw [layerMean_of_notMem h]
      symm
      simp only [indicator, mem_ofPred_eq, h, ite_false, tsum_zero]
  simp_rw [hf]
  exact Measurable.tsum fun n => (((measurable_label_apply n).comp (measurable_snd.comp measurable_fst))).indicator
    (measurableSet_mem_cell n)

/-- The mean lies near the constant off the set. -/
theorem abs_layerMean_sub_le {V : Window} {A : Layer} {c a b m : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hl : ∀ n, CellIndex V A n → A.label n = c - a ∨ A.label n = c + b) {z : ℂ} (hz : z ∈ points V \ A.trace) :
    |layerMean V A z - c| ≤ m := by
  obtain ⟨n, hn⟩ := exists_cell hz
  rw [layerMean_of_mem hn]
  rcases hl n (index_of_mem hn) with h | h
  · rw [h, show c - a - c = -a by ring, abs_neg]; exact ha
  · rw [h, show c + b - c = b by ring]; exact hb

end CriticalFK.P202
