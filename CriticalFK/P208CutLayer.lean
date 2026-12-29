import CriticalFK.P209Cut
import CriticalFK.P208ComparisonBase

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P208
open S10 P202 P209

/-- Cutting an arbitrary parent layer uses its mean on each new cell.
The shift is the real relative lift, not its residue class. -/
def comparisonCut (U : Window) (s : Side) (W : Wall) (k : ℝ) (A : Layer) : Layer :=
  cutL s W A fun n => layerMean U A (rationalPoint n) + k

theorem measurable_comparisonCut (U : Window) (s : Side) (W : Wall) (k : ℝ) :
    Measurable (comparisonCut U s W k) := by
  apply measurable_cutL s measurable_const measurable_id
  apply measurable_pi_lambda
  intro n
  exact (measurable_layerMean.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)).add_const k

theorem cut_interior {W : Wall} (hW : W.Valid) (s : Side) (A : Layer) (m : ℕ → ℝ) :
    (cutL s W A m).trace ∩ points (sideWindow W s) = A.trace ∩ points (sideWindow W s) := by
  rw [cutL_trace, sw_eq hW]
  ext z
  constructor
  · rintro ⟨hz | hz, hD⟩
    · have hs : pt z ∈ W.side s := by rwa [points_sideWindow hW] at hD
      exact ((side_disj hW s).le_bot ⟨hs, hz⟩).elim
    · exact ⟨hz.2, hD⟩
  · rintro ⟨hz, hD⟩
    exact ⟨Or.inr ⟨subset_closure hD, hz⟩, hD⟩

theorem cut_off {W : Wall} (hW : W.Valid) (s : Side) (A : Layer) (m : ℕ → ℝ) :
    points (offL (sideWindow W s) (cutL s W A m)) = points (sideWindow W s) \ A.trace := by
  rw [points_offL]
  have hi := cut_interior hW s A m
  ext z
  constructor
  · rintro ⟨hD, hn⟩
    exact ⟨hD, fun hz => hn ((hi.symm.subset ⟨hz, hD⟩).1)⟩
  · rintro ⟨hD, hn⟩
    exact ⟨hD, fun hz => hn ((hi.subset ⟨hz, hD⟩).1)⟩

theorem cut_valid {W : Wall} (hW : W.Valid) (s : Side) (A : Layer) (m : ℕ → ℝ) :
    ValidLayer (sideWindow W s) (cutL s W A m) := by
  refine ⟨?_, ?_, fun n hn => ?_, fun _ hz => exists_cell hz, fun n j hnj => ?_⟩
  · intro z hz
    have hcl : z ∈ closure (points (sideWindow W s)) := hz.1
    have hn : z ∉ points (sideWindow W s) := by
      have ho : IsOpen (points (sideWindow W s)) := (sideWindow W s).isOpen
      simpa only [ho.interior_eq] using hz.2
    have hh := closure_sw s W (show z ∈ closure (points (sw s W)) by rwa [sw_eq hW])
    rw [sw_eq hW] at hh
    exact Or.inl (hh.resolve_left hn)
  · intro z hz
    rw [cutL_trace, sw_eq hW] at hz
    rcases hz with hz | hz
    · rw [points_sideWindow hW, ← closure_pre _ (side_open hW s), (sides hW s).closureA]
      exact Or.inr hz
    · exact hz.1
  · rw [points_cell hn]
    exact isConnected_connectedComponentIn_iff.2 hn.1
  · exact disjoint_left.2 fun _ hz hj => hnj (cell_unique hz hj)

theorem cut_null {U : Window} {W : Wall} (hW : W.Valid) {s : Side}
    (hDU : sideWindow W s ≤ U) {A : Layer}
    (hn : volume (A.trace ∩ points U) = 0) (m : ℕ → ℝ) :
    volume ((cutL s W A m).trace ∩ points (sideWindow W s)) = 0 := by
  rw [cut_interior hW]
  exact measure_mono_null (inter_subset_inter_right _ hDU) hn

theorem side_exterior_connected {W : Wall} (hW : W.Valid) (s : Side) :
    IsConnected (points (sideWindow W s))ᶜ := by
  obtain ⟨z, hz⟩ := sideWindow_nonempty hW s.opp
  have hzs : pt z ∈ W.side s.opp := by rwa [points_sideWindow hW] at hz
  have hc : IsConnected (points (sideWindow W s.opp)) := by
    rw [sideWindow_eq hW hzs, points_component, comp_plane (isClosed_trace _) z]
    exact isConnected_connectedComponentIn_iff.2
      (fun hn => (side_disj hW s.opp).le_bot ⟨hzs, hn⟩)
  have he : (points (sideWindow W s))ᶜ = closure (points (sideWindow W s.opp)) := by
    rw [points_sideWindow hW s, points_sideWindow hW s.opp,
      ← closure_pre _ (side_open hW s.opp), (sides hW s.opp).closureA]
    ext w
    constructor
    · intro hn
      by_cases ht : pt w ∈ W.loop.trace
      · exact Or.inr ht
      · left
        exact ((sides hW s).union ▸ ht : pt w ∈ W.side s ∪ W.side s.opp).resolve_left hn
    · rintro (ho | ht) hs
      · exact (sides hW s).disj.le_bot ⟨hs, ho⟩
      · exact (side_disj hW s).le_bot ⟨hs, ht⟩
  rw [he]
  exact hc.closure

theorem cut_connected {U : Window} (hU : ZBAdmissible U)
    {W : Wall} (hW : W.Valid) {s : Side} (hDU : sideWindow W s ≤ U)
    {A : Layer} (hc : IsConnected (A.trace ∪ (points U)ᶜ)) (m : ℕ → ℝ) :
    IsConnected ((cutL s W A m).trace ∪ (points (sideWindow W s))ᶜ) := by
  have he : (cutL s W A m).trace ∪ (points (sideWindow W s))ᶜ =
      (A.trace ∪ (points U)ᶜ) ∪ (points (sideWindow W s))ᶜ := by
    ext z
    constructor
    · rintro (hz | hz)
      · by_cases hD : z ∈ points (sideWindow W s)
        · exact Or.inl (Or.inl ((cut_interior hW s A m).subset ⟨hz, hD⟩).1)
        · exact Or.inr hD
      · exact Or.inr hz
    · rintro ((hz | hz) | hz)
      · by_cases hD : z ∈ points (sideWindow W s)
        · exact Or.inl ((cut_interior hW s A m).symm.subset ⟨hz, hD⟩).1
        · exact Or.inr hD
      · exact Or.inr fun hD => hz (hDU hD)
      · exact Or.inr hz
  rw [he]
  have hext : ((points U)ᶜ).Nonempty := by
    by_contra hn
    have htop : U = ⊤ := TopologicalSpace.Opens.ext
      (compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn))
    exact Lib.N25_3Fin.not_adm_top (htop ▸ hU)
  obtain ⟨z, hz⟩ := hext
  exact hc.union ⟨z, Or.inr hz, fun hD => hz (hDU hD)⟩ (side_exterior_connected hW s)

theorem comparisonCut_mean {U : Window} {W : Wall} (hW : W.Valid) {s : Side}
    (hDU : sideWindow W s ≤ U) (k : ℝ) (A : Layer) {z : ℂ}
    (hz : z ∈ points (sideWindow W s) \ A.trace) :
    layerMean (sideWindow W s) (comparisonCut U s W k A) z = layerMean U A z + k := by
  let C := comparisonCut U s W k A
  have hoff : points (offL (sideWindow W s) C) = points (sideWindow W s) \ A.trace :=
    cut_off hW s A _
  have hz' : z ∈ points (sideWindow W s) \ C.trace := by rwa [← points_offL, hoff]
  obtain ⟨n, hn⟩ := exists_cell hz'
  have hi := index_of_mem hn
  rw [layerMean_of_mem hn]
  change layerMean U A (rationalPoint n) + k = _
  congr 1
  have hsub : points (cell (sideWindow W s) C n) ⊆ points U \ A.trace := by
    intro w hw
    have hh := cell_le (sideWindow W s) C n hw
    change w ∈ points (offL (sideWindow W s) C) at hh
    rw [hoff] at hh
    exact ⟨hDU hh.1, hh.2⟩
  obtain ⟨i, hzi⟩ := exists_cell (show z ∈ points U \ A.trace from hsub hn)
  have hii := index_of_mem hzi
  have hr : rationalPoint n ∈ points (cell U A i) := by
    rw [points_cell hii] at hzi ⊢
    rw [connectedComponentIn_eq hzi]
    rw [points_cell hi] at hn hsub
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hn hsub
      (mem_connectedComponentIn hi.1)
  rw [layerMean_of_mem hzi, layerMean_of_mem hr]

theorem comparisonCut_labels {U : Window} {W : Wall} (hW : W.Valid) {s : Side}
    (hDU : sideWindow W s ≤ U) {A : Layer} {c a b : ℝ}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b)
    (k : ℝ) : ∀ n, CellIndex (sideWindow W s) (comparisonCut U s W k A) n →
      (comparisonCut U s W k A).label n = c + k - a ∨
        (comparisonCut U s W k A).label n = c + k + b := by
  intro n hn
  have hz : rationalPoint n ∈ points (sideWindow W s) \ A.trace := by
    rw [← cut_off hW s A (fun n => layerMean U A (rationalPoint n) + k), points_offL]
    exact hn.1
  obtain ⟨i, hi⟩ := exists_cell (show rationalPoint n ∈ points U \ A.trace from ⟨hDU hz.1, hz.2⟩)
  change layerMean U A (rationalPoint n) + k = _ ∨ _
  rw [layerMean_of_mem hi]
  rcases hl i (index_of_mem hi) with h | h
  · left; rw [h]; ring
  · right; change layerMean U A (rationalPoint n) + k = _
    rw [layerMean_of_mem hi, h]; ring

#print axioms cut_connected
#print axioms comparisonCut_mean
end CriticalFK.P208
