import CriticalFK.P1864Match
import CriticalFK.P1864Near

/-! P1864: from the plates to the cells in the disks (`show_same`). The point of the disk over the pole is filled by limits, since the layer
has no isolated points in the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 S11 P214 P223 P227 P231 K13 P1832 P1853
open S04 (DiskAut autMap)
open P475 (push Cells)

/-- No isolated point of the layer in the disk. -/
def NoIso (A : Layer) : Prop := ∀ z ∈ points dWin, z ∈ A.trace → ∃ᶠ w in 𝓝[≠] z, w ∈ A.trace

theorem no_iso (m : ℝ) : ∀ᵐ k ∂gffLaw dWin (fun _ => m * heightGap), NoIso (fullLayer dWin m k) := by
  filter_upwards [(P212.map_spec (tv_map (m * heightGap))).1] with k hk z hz ht hn
  have hc : IsConnected ((fullLayer dWin m k).trace ∪ (points dWin)ᶜ) := hk.2.2.1
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ (fullLayer dWin m k).trace := by simpa [Filter.Frequently] using hn
  obtain ⟨U, hU, hzU, hs⟩ := mem_nhdsWithin.1 (h1.and (mem_nhdsWithin_of_mem_nhds (dWin.isOpen.mem_nhds hz)))
  have two : (2 : ℂ) ∉ points dWin := fun h => by
    have := P88.mem_disk.1 h; norm_num at this
  obtain ⟨w, hw, hw1, hw2⟩ := hc.isPreconnected U {z}ᶜ hU isOpen_compl_singleton
    (fun x _ => (em (x = z)).elim (fun h => .inl (h ▸ hzU)) .inr) ⟨z, .inl ht, hzU⟩ ⟨2, .inr two, fun h => two (mem_singleton_iff.1 h ▸ hz)⟩
  have := hs ⟨hw1, hw2⟩
  exact hw.elim this.1 fun h => h this.2

theorem aut_punct (a : DiskAut) {z : ℂ} (hz : z ∈ points dWin) : Tendsto (autMap a) (𝓝[≠] z) (𝓝[≠] (autMap a z)) := by
  have hz' : ‖z‖ < 1 := P88.mem_disk.1 hz
  have hc : ContinuousAt (autMap a) z := (P100.aut_cont a).continuousAt (Metric.closedBall_mem_nhds_of_mem (by simpa using hz'))
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (dWin.isOpen.mem_nhds hz), self_mem_nhdsWithin] with w hw hne h
  exact hne (P100.aut_inj a (P88.mem_disk.1 hw).le hz'.le h)

theorem aut_disk (a : DiskAut) {z : ℂ} (hz : z ∈ points dWin) : autMap a z ∈ points dWin :=
  P88.mem_disk.2 (P88.autMap_lt a (P88.mem_disk.1 hz))

/-- One point of two layers: the same up to the change of chart and the constant. -/
def Twin (A B : Layer) (a : DiskAut) (c c' : ℝ) (w : ℂ) : Prop :=
  (w ∈ B.trace ↔ autMap a w ∈ A.trace) ∧ (w ∉ B.trace → layerMean dWin B w - c' = layerMean dWin A (autMap a w) - c)

/-- Limits fill the missing point. -/
theorem fill {A B : Layer} (hA : NoIso A) (hB : NoIso B) {a : DiskAut} {c c' : ℝ} {z : ℂ} (hz : z ∈ points dWin)
    (h : ∀ᶠ w in 𝓝[≠] z, Twin A B a c c' w) : Twin A B a c c' z := by
  have ho : ∀ {C : Layer} {x : ℂ}, x ∉ C.trace → ∀ᶠ w in 𝓝 x, w ∉ C.trace := fun hx => (Layer.closed _).isClosed.isOpen_compl.mem_nhds hx
  have t := aut_punct a hz
  have t' := t.mono_right (nhdsWithin_le_nhds (s := {autMap a z}ᶜ))
  have hfz := aut_disk a hz
  have key : z ∈ B.trace ↔ autMap a z ∈ A.trace := by
    constructor
    · intro h1
      by_contra h2
      refine hB z hz h1 ?_
      filter_upwards [h, t'.eventually (ho h2)] with w h3 h4 h5
      exact h4 (h3.1.1 h5)
    · intro h1
      by_contra h2
      refine hA _ hfz h1 ?_
      have g := aut_punct (P88.autI a) hfz
      rw [P88.autI_autMap a (P88.mem_disk.1 hz).le] at g
      filter_upwards [g.eventually (h.and ((ho h2).filter_mono nhdsWithin_le_nhds)), mem_nhdsWithin_of_mem_nhds (dWin.isOpen.mem_nhds hfz)] with u h3 h4 h5
      refine h3.2 (h3.1.1.2 ?_)
      rw [P88.autMap_autI a (P88.mem_disk.1 h4).le]; exact h5
  refine ⟨key, fun h1 => ?_⟩
  have h2 : autMap a z ∉ A.trace := fun h => h1 (key.2 h)
  obtain ⟨w, h3, h4, h5, h6⟩ := (h.and (((ho h1).filter_mono nhdsWithin_le_nhds).and (((mean_local hz h1).filter_mono nhdsWithin_le_nhds).and
    (t'.eventually (mean_local hfz h2))))).exists
  rw [← h5, ← h6]; exact h3.2 h4

theorem conf_disk (a : DiskAut) : SupercriticalConformalCovariance.IsConformalBijection (autMap a) (points dWin) (points dWin) := by
  refine ⟨(P88.conf_aut a).diff, (P88.conf_aut a).maps, (P88.conf_aut a).inj, fun w hw => ?_⟩
  exact ⟨autMap (P88.autI a) w, aut_disk _ hw, P88.autMap_autI a (P88.mem_disk.1 hw).le⟩

/-- **The same cells.** -/
theorem show_twin {a : DiskAut} {c c' : ℝ} {J J' : Fld dWin} (h : ∀ w ∈ points dWin, Twin (P475.tv dWin c J) (P475.tv dWin c' J') a c c' w) :
    push (autMap a) (Show c' J') = Show c J := by
  set A := P475.tv dWin c J with hA
  set B := P475.tv dWin c' J' with hB
  have hc := P475.push_cells (V := dWin) (f := autMap a) (conf_disk a) (A := P211.upL (c - c') B) (B := A) (fun z hz => by
      rw [P201.mem_off, P201.mem_off]
      exact ⟨fun k => ⟨aut_disk a hz, fun k' => k.2 ((h z hz).1.2 k')⟩, fun k => ⟨hz, fun k' => k.2 ((h z hz).1.1 k')⟩⟩)
    (fun n hn => by
      have hn : CellIndex dWin B n := hn
      have h1 : rationalPoint n ∈ points (cell dWin B n) := by
        rw [P201.cell_eq]
        exact P201.mem_cel.2 ⟨((P201.cellIndex_iff _ _ _).1 hn).1, P201.ix_rat ((P201.cellIndex_iff _ _ _).1 hn), (P201.cellIndex_iff _ _ _).1 hn⟩
      have h2 := P202.cell_le _ _ _ h1
      change _ ∈ points (P202.offL _ _) at h2
      rw [P202.points_offL] at h2
      have h3 := (h _ h2.1).2 h2.2
      rw [P202.layerMean_of_mem h1] at h3
      show B.label n + (c - c') = _
      linarith)
  have e : Cells dWin (P211.upL (c - c') B) = (fun q => (q.1, q.2 + (c - c'))) '' Cells dWin B := by
    ext q
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, rfl⟩
  unfold Show
  rw [← hA, ← hB, ← hc, e]
  unfold P475.push
  simp only [image_image]
  refine image_congr fun q _ => Prod.ext rfl ?_
  show q.2 - c' = q.2 + (c - c') - c
  ring

end CriticalFK.P1864
