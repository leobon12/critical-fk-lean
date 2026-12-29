import CriticalFK.P470Rem
import CriticalFK.P470LinkB

/-! P470, part 15: the clock runs from the first moment on. There are cuts right after the start, so the last raw time at the quantum
time of the separation is the separation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S05 S44
open P112 (Marks)
open P100 (Fine2 Cuts)
open P230 (posi rawT qT)

local notation "ℍₒ" => QuantumZipper.H

variable {h : HField} {d : MarkedD} {g : Geometry}

theorem not_tour_zero (g : Geometry) : ¬ InTour g 0 := by
  rintro ⟨j, a, b, -, h, -⟩; exact absurd h (not_lt.2 zero_le)

/-- **Cuts right after the start.** -/
theorem tour_early (T : IsTour h g) (L : Lps h) (hd : Marks d) (hf : Fine2 g)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v) {r : ℝ≥0} (hr : 0 < r) :
    ∃ n ∈ posi d g, 0 < rawT d g n ∧ rawT d g n < r := by
  have hpos : 0 < g.clock r := by
    by_contra hc
    have h0 : g.clock 0 = g.clock r := by rw [T.clock.2.2.1]; exact (le_zero_iff.1 (not_lt.1 hc)).symm
    obtain ⟨j, a, b, hj, ha, hb⟩ := T.pause 0 r hr h0
    obtain rfl := le_zero_iff.1 ha
    obtain ⟨n, hn, R⟩ := T.tours j 0 b hj
    have h1 : g.full 0 ∈ ring h n := R.onto ▸ mem_image_of_mem _ ⟨le_rfl, R.lt.le⟩
    have h2 : g.full 0 ∈ ℍₒ := (L.op n hn).2.2.2 (frontier_subset_closure h1)
    rw [hf.gen.full0] at h2
    exact absurd h2 (by simp [QuantumZipper.H])
  obtain ⟨n, hn, hu, hv⟩ := hD 0 (g.clock r) hpos
  obtain ⟨j, ⟨a, b, hj, R⟩, -⟩ := T.all n hn
  have hb : b < r := by
    by_contra hc
    have := T.clock.2.1 (not_lt.1 hc)
    rw [R.still b ⟨R.lt.le, le_rfl⟩] at this
    exact absurd hv (not_lt.2 this)
  obtain ⟨ζ, hζ⟩ := (L.op n hn).2.1.nonempty
  obtain ⟨h1, h2, c⟩ := tour_cut T L hd hf.gen hj hn R hζ
  have hp := c.probe hd hf.fair
  have hq := c.birth_eq hd hf.fair hp
  have e : rawT d g (firstProbe (bornRegion d g (P114.Ma d ζ))) = b := by
    show (birthTime d g _).toNNReal = _
    rw [hq, h1, ENNReal.toNNReal_coe]
  refine ⟨_, ⟨_, c.raw hd hf.fair 2, ?_⟩, ?_, ?_⟩
  · show decide (isPositiveBirth g (birthTime d g _).toNNReal) = true
    rw [hq, h1, ENNReal.toNNReal_coe]
    exact decide_eq_true ⟨j, a, b, hj, rfl⟩
  · rw [e]; exact zero_le.trans_lt R.lt
  · rw [e]; exact hb

end CriticalFK.P470
