import CriticalFK.P1977Layer
import CriticalFK.P1945Read

/-! P1977, part 3: **cells in a chart.** `WinIn`: two open sets correspond in the chart q; then their components correspond (`cell_fwd`, `cell_bwd`).
`Rel`: a layer A of the window V and a layer B of the window W correspond, the labels differ by s. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227

/-- The open sets correspond in the chart. -/
def WinIn (q : QuantumChart) (O O' : Window) : Prop := ∀ z ∈ points (offPole q), (z ∈ points O ↔ q.coord z ∈ points O')

/-- The layers correspond in the chart, the labels differ by s. -/
structure Rel (q : QuantumChart) (V W : Window) (A B : Layer) (s : ℝ) : Prop where
  win : WinIn q (P201.off V A) (P201.off W B)
  lab : ∀ z ∈ points (offPole q), z ∈ points (P201.off V A) → layerMean W B (q.coord z) = layerMean V A z + s

/-- The image of a window, read in the plane. -/
def img (q : QuantumChart) (C : Window) : Window := win (q.coord '' (points C ∩ points (offPole q)))

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ z ∈ IGBlueprint.D := by rw [P212.pD]

variable {q : QuantumChart} {D V W C : Window} {A B : Layer} {s : ℝ}

theorem coord_eq {z : ℂ} {w : ℂ} (h : q.embed z = pt w) : q.coord z = w := by unfold QuantumChart.coord; rw [h]; rfl

theorem off_mem {z w : ℂ} (hz : z ∈ IGBlueprint.D) (h : q.embed z = pt w) : z ∈ points (offPole q) := by
  rw [points_offPole, poles_closed]
  exact ⟨hz, fun h0 => OnePoint.coe_ne_infty w (h.symm.trans h0)⟩

theorem off_D {z : ℂ} (hz : z ∈ points (offPole q)) : z ∈ IGBlueprint.D := by rw [points_offPole] at hz; exact hz.1

theorem image_eq (hC : C ≤ dWin) : pt ⁻¹' (q.embed '' points C) = q.coord '' (points C ∩ points (offPole q)) := by
  ext w
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, ⟨hz, off_mem (mem_dWin.1 (hC hz)) e⟩, coord_eq e⟩
  · rintro ⟨z, ⟨hz, hz2⟩, rfl⟩
    exact ⟨z, hz, (coord_val hz2).symm⟩

/-- The way back from the domain. -/
theorem back_spec (h : Fits q D) {y : ℂ} (hy : y ∈ points D) :
    q.inverse (pt y) ∈ points (offPole q) ∧ q.coord (q.inverse (pt y)) = y := by
  obtain ⟨z, hz, e⟩ := h.mem_iff.2 hy
  have e1 : q.inverse (pt y) = z := by rw [← e, q.inverse_embed h.2 (subset_closure hz)]
  rw [e1]; exact ⟨off_mem hz e, coord_eq e⟩

theorem back_coord (h : Fits q D) {z : ℂ} (hz : z ∈ points (offPole q)) : q.inverse (pt (q.coord z)) = z := by
  rw [coord_val hz, q.inverse_embed h.2 (subset_closure (off_D hz))]

theorem back_cont (h : Fits q D) : ContinuousOn (fun w : ℂ => q.inverse (pt w)) (points D) :=
  h.inverse_cont.comp OnePoint.continuous_coe.continuousOn fun _ hw => image_mono subset_closure (h.mem_iff.2 hw)

theorem points_img (h : Fits q D) : points (img q C) = q.coord '' (points C ∩ points (offPole q)) := by
  have e : q.coord '' (points C ∩ points (offPole q)) = points D ∩ (fun w : ℂ => q.inverse (pt w)) ⁻¹' points C := by
    ext y
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(P231.coord_into h).maps h2, by show q.inverse (pt (q.coord z)) ∈ points C; rw [back_coord h h2]; exact h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨h2, (back_spec h h1).1⟩, (back_spec h h1).2⟩
  have ho : IsOpen (q.coord '' (points C ∩ points (offPole q))) := by
    rw [e]; exact (back_cont h).isOpen_inter_preimage D.isOpen C.isOpen
  exact ho.interior_eq

theorem img_iff (h : Fits q D) {z : ℂ} (hz : z ∈ points (offPole q)) : q.coord z ∈ points (img q C) ↔ z ∈ points C := by
  rw [points_img h]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, e⟩; rwa [← (P231.coord_into h).inj h2 hz e]
  · exact fun h1 => ⟨z, ⟨h1, hz⟩, rfl⟩

theorem img_le (h : Fits q D) : img q C ≤ D := fun y hy => by
  have hy : y ∈ points (img q C) := hy
  rw [points_img h] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact (P231.coord_into h).maps hz.2

/-- Off the pole an open set does not get disconnected. -/
theorem conn_off (h : Fits q D) {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hd : O ⊆ IGBlueprint.D) : IsPreconnected (O ∩ points (offPole q)) := by
  by_cases hp : ∃ p ∈ O, q.embed p = pole
  · obtain ⟨p, hp, e⟩ := hp
    have e2 : O ∩ points (offPole q) = O \ {p} := by
      ext z
      rw [points_offPole, poles_closed]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, fun h3 => h2 (by rw [show z = p from h3]; exact e)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hd h1, fun h3 => h2 (h.2 (subset_closure (hd h1)) (subset_closure (hd hp)) (h3.trans e.symm))⟩
    rw [e2]; exact P223.punct hO hc p
  · have e2 : O ∩ points (offPole q) = O := by
      refine inter_eq_left.2 fun z hz => ?_
      rw [points_offPole, poles_closed]
      exact ⟨hd hz, fun h3 => hp ⟨z, hz, h3⟩⟩
    rw [e2]; exact hc

/-- **Components go to components.** -/
theorem comp_image (h : Fits q D) {O O' : Window} (hO : O ≤ dWin) (hO' : O' ≤ D) (r : WinIn q O O') {z : ℂ} (hz : z ∈ points O)
    (hzo : z ∈ points (offPole q)) :
    q.coord '' (connectedComponentIn (points O) z ∩ points (offPole q)) = connectedComponentIn (points O') (q.coord z) := by
  have hs := connectedComponentIn_subset (points O) z
  refine Subset.antisymm ?_ ?_
  · have h1 := conn_off h O.isOpen.connectedComponentIn isPreconnected_connectedComponentIn (hs.trans fun u hu => mem_dWin.1 (hO hu))
    refine (h1.image q.coord ((P231.coord_into h).diff.continuousOn.mono inter_subset_right)).subset_connectedComponentIn
      ⟨z, ⟨mem_connectedComponentIn hz, hzo⟩, rfl⟩ ?_
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    exact (r u h2).1 (hs h1)
  · intro y hy
    have hs' := connectedComponentIn_subset (points O') (q.coord z)
    have h1 : IsPreconnected ((fun w : ℂ => q.inverse (pt w)) '' connectedComponentIn (points O') (q.coord z)) :=
      isPreconnected_connectedComponentIn.image _ ((back_cont h).mono (hs'.trans hO'))
    have h2 := h1.subset_connectedComponentIn (x := z) (F := points O) ⟨q.coord z, mem_connectedComponentIn ((r z hzo).1 hz), back_coord h hzo⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, b⟩ := back_spec h (hO' (hs' hu))
      exact (r _ a).2 (by rw [b]; exact hs' hu))
    obtain ⟨a, b⟩ := back_spec h (hO' (hs' hy))
    exact ⟨_, ⟨h2 (mem_image_of_mem _ hy), a⟩, b⟩

/-- A cell has a point off the pole. -/
theorem exists_off (h : Fits q D) {O : Set ℂ} (hO : IsOpen O) (hn : O.Nonempty) (hd : O ⊆ IGBlueprint.D) : ∃ z ∈ O, z ∈ points (offPole q) := by
  by_contra hc
  push Not at hc
  have h1 : O ⊆ q.poles := fun z hz => by
    by_contra h2
    exact hc z hz (by rw [points_offPole]; exact ⟨hd hz, h2⟩)
  obtain ⟨z, hz⟩ := hn
  have h3 : O ⊆ {z} := fun u hu => h.2 (subset_closure (hd hu)) (subset_closure (hd hz)) ((h1 hu).2.trans (h1 hz).2.symm)
  exact (hO.measure_pos volume ⟨z, hz⟩).ne' (measure_mono_null h3 (measure_singleton _))

theorem off_sub {i : ℕ} : points (cell V A i) ⊆ points (P201.off V A) := fun z hz => by
  have := P202.cell_le V A i hz
  change z ∈ points (P202.offL V A) at this
  rw [P202.points_offL] at this; exact this

section
variable (h : Fits q D) (hV : V ≤ dWin) (hW : W ≤ D) (r : Rel q V W A B s)
include h hV hW r

theorem cell_at {i j : ℕ} {z : ℂ} (hz : z ∈ points (cell V A i)) (hzo : z ∈ points (offPole q)) (hj : q.coord z ∈ points (cell W B j)) :
    points (cell W B j) = pt ⁻¹' (q.embed '' points (cell V A i)) ∧ B.label j = A.label i + s := by
  have hi := P202.index_of_mem hz
  have hj' := P202.index_of_mem hj
  have hle : P201.off V A ≤ dWin := (P201.off_le V A).trans hV
  refine ⟨?_, ?_⟩
  · rw [image_eq ((P202.cell_le' V A i).trans hV)]
    have h1 := hz
    have h2 := hj
    rw [P202.points_cell hi] at h1
    rw [P202.points_cell hj'] at h2
    rw [P202.points_cell hi, P202.points_cell hj', connectedComponentIn_eq h1, connectedComponentIn_eq h2]
    exact (comp_image h hle ((P201.off_le W B).trans hW) r.win (off_sub hz) hzo).symm
  · have := r.lab z hzo (off_sub hz)
    rwa [P202.layerMean_of_mem hz, P202.layerMean_of_mem hj] at this

theorem cell_fwd {i : ℕ} (hi : CellIndex V A i) : ∃ j, CellIndex W B j ∧ (∃ z ∈ points (cell V A i), z ∈ points (offPole q) ∧ q.coord z ∈ points (cell W B j)) ∧
    points (cell W B j) = pt ⁻¹' (q.embed '' points (cell V A i)) ∧ B.label j = A.label i + s := by
  obtain ⟨z, hz, hzo⟩ := exists_off h (cell V A i).isOpen ⟨_, P211.cell_nonempty hi⟩ fun u hu => mem_dWin.1 (hV (P202.cell_le' V A i hu))
  obtain ⟨j, hj⟩ := P202.exists_cell ((r.win z hzo).1 (off_sub hz))
  exact ⟨j, P202.index_of_mem hj, ⟨z, hz, hzo, hj⟩, cell_at h hV hW r hz hzo hj⟩

theorem cell_bwd {j : ℕ} (hj : CellIndex W B j) : ∃ i, CellIndex V A i ∧ (∃ z ∈ points (cell V A i), z ∈ points (offPole q) ∧ q.coord z ∈ points (cell W B j)) ∧
    points (cell W B j) = pt ⁻¹' (q.embed '' points (cell V A i)) ∧ B.label j = A.label i + s := by
  have hw := P211.cell_nonempty hj
  obtain ⟨a, b⟩ := back_spec h (hW (P202.cell_le' W B j hw))
  obtain ⟨i, hi⟩ := P202.exists_cell ((r.win _ a).2 (by rw [b]; exact off_sub hw))
  rw [← b] at hw
  exact ⟨i, P202.index_of_mem hi, ⟨_, hi, a, hw⟩, cell_at h hV hW r hi a hw⟩
end

end CriticalFK.P1977
