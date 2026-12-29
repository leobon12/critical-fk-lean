import CriticalFK.P84AreaError

/-! `U3.areaError`: the blue side of a loop against its blue filling. -/
noncomputable section
open Set Topology MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P84
open ST1 S03

theorem cut_area (ht : U3_tutte) {n : ℕ+} (m : MarkedLoop n) {k l : ℕ} (w : RingWord k l)
    (D : Disk k) (E : Disk l) (hb : m.start.2 = false) (h : IsRingCut m w D E) :
    0 ≤ blueArea (ST1.representative m.map) m.loop - diskVolume D/(2*(n:ℝ)) ∧
    blueArea (ST1.representative m.map) m.loop - diskVolume D/(2*(n:ℝ)) ≤
      (k+l:ℕ)/(2*(n:ℝ)) := by
  obtain ⟨hk, hl, hc⟩ := (ringCut_iff ht m w D E).mp h
  obtain ⟨A, B, bl, hA, -, -, -, hS, -⟩ := sides_of_cut ht (M := m.map) (t := m.start) hc
  have H := hS hb
  rw [show comp (representative m.map) m.start = m.loop from m.onLoop] at H
  have := area_bounds H (side_facts ht m.map) hA
  have hN : bluePerimeter (representative m.map) m.loop +
      redPerimeter (representative m.map) m.loop = k + l := by rw [← hk, ← hl]
  rwa [hN] at this

/-- `U3.areaError`. -/
theorem U3_areaError_of (ht : S03.U3_tutte) : S03.U3_areaError := by
  refine ⟨fun n m k l w D E hb h => cut_area ht m w D E hb h, fun n M L => area_clause M L, ?_⟩
  intro C eps hC he
  have hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := P70.U3_units_of.2.2.2.2.2.2.2.1
  obtain ⟨N, hN⟩ := (hB.eventually (gt_mem_nhds (show 0 < 2*eps/C by positivity))).exists_forall_of_atTop
  refine ⟨N, fun n m k l w D E hn hkl hb h => ?_⟩
  obtain ⟨h1, h2⟩ := cut_area ht m w D E hb h
  rw [abs_of_nonneg h1]
  refine h2.trans ?_
  have hn0 : (0:ℝ) < n := by exact_mod_cast n.pos
  have h3 := hN n hn
  rw [div_lt_div_iff₀ hn0 hC] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith

#print axioms U3_areaError_of
end CriticalFK.P84
