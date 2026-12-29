import CriticalFK.P2270Reach
import CriticalFK.P2205Kinds
import CriticalFK.P1487Rim
import CriticalFK.P1312Limit
import CriticalFK.P2051Rows
import CriticalFK.P2064Mate

/-! P2270, part 6: the active and the paired slot of a bridge are the two sides of one edge of the map (`same_edge`), so the cell of the bridge is the edge of the paired slot. A deep label
gives `Inner`, and the place of the bridge lies in every window around it (`spot_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 S03 P701 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2025 P2205
open P2265 (Big)

theorem paired_eq {b b' : SlotFrame} {s : F14.Side} {j q : ℕ} (h : bridgeSlots b s j q = some b') : (b.sideList s)[(b'.sideList s).length + 1]? = some q := by
  unfold bridgeSlots at h
  split_ifs at h with h1
  simp only at h
  split_ifs at h with h2
  obtain ⟨d, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, h4, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h5
  have h6 : (b'.sideList s).length = (b.sideList s).length - j - 2 := by
    rw [← Option.some.inj h]
    cases s <;> simp [SlotFrame.replace, SlotFrame.sideList] <;> omega
  rw [h6, ← h5.1, ← h3]
  congr 1; omega

theorem same_edge {k : ℕ} {y : FiniteSample k} {z e} (h : IsPeelEvent y z e) (hx : Exact z.disk) {s : F14.Side} {q v : ℕ} (hs : e.step = .bridge s q)
    (hv : (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v) : activeEdgeTrace z = ⋃ a : TutteSide (ST1.representative y.1.1), ⋃ _ : sideNumber a = v, tutteSideTrace _ a := by
  have h1 := h.2.2.1
  have hm := h.2.2.2.2
  rw [hs] at hm
  cases hi : e.instruction with
  | face => rw [hi] at hm; exact hm.elim
  | bridge s1 j1 p1 =>
    rw [hi] at hm h1
    obtain ⟨rfl, rfl, -, -, d, hd, hd'⟩ := hm
    obtain rfl := Option.some.inj (hv.symm.trans (paired_eq h1))
    rw [hx.1] at hd'
    ext w
    simp only [activeEdgeTrace, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hw⟩
      refine ⟨_, hd', ?_⟩
      rw [P1487.trace_flip, ← P656.sideNumber_injective (ha.trans hd.symm)]; exact hw
    · rintro ⟨a, ha, hw⟩
      refine ⟨d, hd, ?_⟩
      rw [P656.sideNumber_injective (ha.trans hd'.symm), P1487.trace_flip] at hw; exact hw

theorem foldr_mem : ∀ {L : List ℕ}, 0 < L.foldr max 0 → L.foldr max 0 ∈ L
  | [], h => by simp at h
  | a :: L, h => by
    simp only [List.foldr_cons] at h ⊢
    rcases max_choice a (L.foldr max 0) with e | e
    · rw [e]; exact List.mem_cons_self
    · rw [e] at h ⊢; exact List.mem_cons_of_mem _ (foldr_mem h)

theorem ports_two (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) {k : ℕ} (hk : 2 ≤ k) : chartInterface x P h m (i, true, k) = [] := by
  have key : ∀ p : MosaicPiece x, p.outputs[k]? = none := fun p => List.getElem?_eq_none ((P2051.outputs_le p).trans hk)
  unfold chartInterface
  split
  · rfl
  · simp [key]

section deep
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {s : Ω × MosaicMarks} {p : BoundaryPort}

theorem deep_inner (hP : Tendsto x.primary.scale atTop atTop) {d : ℕ → ℤ} {ω : ℝ} (hω : 0 < ω) (hd : Tendsto (fun j => (d j : ℝ) / x.primary.scale j) atTop (𝓝 ω))
    (H : Deep x.primary.scale (face x c s p) d) : Inner x c s p ω ω := by
  obtain ⟨w, ⟨δ, hδ, h1⟩, h2⟩ := H
  refine ⟨max 0 (ω - δ / 2), ω + δ / 2, le_max_left _ _, max_lt hω (by linarith), by linarith, fun α β h3 h4 h5 => ?_⟩
  filter_upwards [h1, h2, hP.eventually_gt_atTop 0, Metric.tendsto_nhds.1 hd (δ / 2) (by positivity)] with j k1 k2 k3 k4 n k5 k6
  rw [Real.dist_eq, abs_lt, div_sub' k3.ne', lt_div_iff₀ k3, div_lt_iff₀ k3] at k4
  have h6 : ω - δ / 2 < α := (le_max_right _ _).trans_lt h3
  obtain ⟨v, e, e1, e2⟩ := k2 n (by
    have : (|(n : ℤ) - d j| : ℝ) < w j := by
      refine lt_of_lt_of_le ?_ k1
      push_cast
      rw [abs_lt]
      constructor <;> nlinarith
    exact_mod_cast this)
  exact ⟨_, e2, by exact_mod_cast e1⟩
end deep

end CriticalFK.P2270
