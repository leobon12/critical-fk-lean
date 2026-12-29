import CriticalFK.P1031Chart
import CriticalFK.P1031Cuts
import CriticalFK.P981Plan

/-! P1031: the boundary masses of matched positive regions agree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1031
open S05 S07 P230 P933 P981

/-- One sample: the marks of the child and the times of the two cuts are not used. -/
theorem size_eq {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ} {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (A : Ok w.1 (inputGeometry c w)) (B : Ok (redirectDisk z a u w) (redirectGeometry z c a u w)) {n m : ℕ}
    (hn : n ∈ posi (redirectDisk z a u w) (redirectGeometry z c a u w)) (hR : RegionMatch D n m) :
    size (redirectDisk z a u w) (redirectGeometry z c a u w) n = size (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) m := by
  obtain ⟨x, hx, -⟩ := hn
  obtain ⟨k, -, ex⟩ := P100.raw_iff.1 hx
  obtain ⟨k0, -, ex0⟩ := P100.raw_iff.1 D.raw_eq
  have hch : D.ch.chart = componentChart (bornRegion w.1 (inputGeometry c w) (rationalPoint D.index)) := by
    rw [D.pinched, ex0]; rfl
  have hdk : D.ch.disk.1 = pulledDisk 2 w.1.1.1 D.ch.chart := by
    rw [hch, D.pinched, ex0]; rfl
  have hC := k0.chart A.marks A.fair
  rw [← hch] at hC
  have hF := k.chart B.marks B.fair
  have hf : P470.FineD (pulledDisk 2 w.1.1.1 (componentChart (bornRegion (redirectDisk z a u w) (redirectGeometry z c a u w) (rationalPoint n)))) := by
    have := B.cuts n x hx
    rw [ex] at this
    exact this
  have hU' := P100.region_sub (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) (rationalPoint m)
  have hW : bornRegion (redirectDisk z a u w) (redirectGeometry z c a u w) (rationalPoint n) ⊆
      bornRegion w.1 (inputGeometry c w) (rationalPoint D.index) := by
    rw [hR]
    exact (image_mono hU').trans hC.bij.image_eq.subset
  have key := length_eq ⟨hC.diff, hC.bij⟩ (P100.region_sub _ _ _) hW ⟨hF.diff, hF.bij⟩ hU' hR hf
  rw [← hdk] at key
  exact congrArg ENNReal.toReal key

theorem Gap3_of : P981.Gap3 := by
  intro htr h z hz c a u hu huz
  filter_upwards [signed_ok htr h hz c, redirect_ok htr h hz c a u hu huz] with w A B
  intro t _ D n m hn _ _ _ hR
  exact size_eq D A B hn hR

end CriticalFK.P1031
