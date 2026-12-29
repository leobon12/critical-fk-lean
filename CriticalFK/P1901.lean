import CriticalFK.P1901Off
import CriticalFK.P1901Walls
import CriticalFK.P1862Plan
import CriticalFK.P202Disk
import CriticalFK.P200Removal

/-! P1901, **`CriticalFK.P1862.Gap2`** (piece LAYER of the plan P1862): an inner side of a loop which lies properly inside the region of a caller lies in
one cell of the full layer of its disk. The loop is a wall (`P1901Walls`), its side misses the full layer of the node (`P1901Off`), and the layer of the node
read in the chart is the layer of the disk (`P1864.fulls_ae`, `P1901Disk`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1901
open S10 S11 P223 P227 P1864 K13 P1832 P1853

theorem inLayer_ae (H : P1761.WallInputs) {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), P1862.InLayer r := by
  filter_upwards [facts_ae H.cle H.six hΛ hq, fulls_ae H.cle H.six hΛ hq, conn_ae H.cle H.six hΛ hq, loops_are_walls H hΛ hq] with r a b c d
  rintro n hn I ⟨l, B, hl, hT, -⟩ hI hne
  obtain ⟨X, hX, e⟩ := d l hl
  have hXv := P202.valid_of (a.fair.good.valid false) hX
  rw [← e] at hT
  obtain ⟨u, rfl⟩ : ∃ u, X.side u = I := by
    rcases P1862.other_side hT (P1862.wall_two hXv true) with h | h
    exacts [⟨_, h.1⟩, ⟨_, h.2⟩]
  have hf := a.fits n hn
  obtain ⟨⟨R, hR, hu⟩, -⟩ := id hf
  have hRe : (quantum r.2.1 n).embed '' IGBlueprint.D = R := embed_image hu
  have hI' : X.side u ⊆ R := hRe ▸ hI
  have hne' : X.side u ≠ R := hRe ▸ hne
  have hoff := off a hn hX hu.2.1.1 hR hI' hne'
  exact in_cell hf (b n hn) (c n hn) hI hT.openA hT.connA fun z hz => disjoint_left.1 hoff (by rw [P209.points_sideWindow hXv]; exact hz)

/-- **The piece LAYER of the plan P1862.** -/
theorem Gap2_of (hs : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) :
    CriticalFK.P1862.Gap2 := fun _ _ _ hΛ hq =>
  inLayer_ae ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩ hΛ hq

end CriticalFK.P1901
#print axioms CriticalFK.P1901.Gap2_of
