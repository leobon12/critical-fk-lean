import CriticalFK.P1695Chain
import CriticalFK.P1159Sweep
import CriticalFK.P1374Window

/-! P1695: a named caller of a repaired run, and the limits of the times which its sweeps and its stop use. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

/-- The named caller e of a repaired run stands at the address a, and its limiting node is v. -/
structure Spot (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (C : ChartCut c)
    (e a : S12.Address) (v : S12.PrimaryNode) : Prop where
  run : Run' c P x m t C
  mem : e ∈ names c
  spot : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a
  node : t a = .inr v

/-- `val` gives the limiting times of the requests of e, in units of the peeling time. -/
def Times (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (val : MosaicTime → ℝ≥0) : Prop :=
  ∀ y, Uses (reqs c) e y →
    Tendsto (fun n => (requestStep (x n) (P n) (reqs c) (m n) e y : ℝ) / F05.peelingTime (P n)) atTop (𝓝 (val y))

/-- From some size on the requests i and i' designate one step of e. -/
def OneJump (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (i i' : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ k, designatedStep (x n) (P n) (reqs c) (m n) e i = some k ∧ designatedStep (x n) (P n) (reqs c) (m n) e i' = some k

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {u : MosaicMarks} {val : MosaicTime → ℝ≥0}

theorem time_lim (h : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)) (y : MosaicTime) :
    Tendsto (fun n => mosaicTime (m n) y) atTop (𝓝 (mosaicTime u y)) := by
  cases y with
  | mark lo hi k => exact tendsto_const_nhds.add (((tendsto_pi_nhds.1 h) (4, [], k)).const_mul _)
  | _ => exact tendsto_const_nhds

theorem designated_congr {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m m' : MosaicMarks} (h : m.2 = m'.2) (e : S12.Address) (i : ℕ) :
    designatedStep x P q m e i = designatedStep x P q m' e i := by unfold designatedStep; rw [h]

/-- The times which a caller uses are legal on every realization. -/
theorem uses_valid {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) {y : MosaicTime} (hy : Uses (reqs c) e y) :
    ValidTime x P (reqs c) m e y := by
  have val : ∀ r ∈ reqs c, ∃ n, (readMosaicPiece x P (reqs c) m n r).Valid P (reqs c) m := fun r hr => by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
    exact ⟨n, h.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := x) (P := P) (m := m) hn))⟩
  rcases hy with ⟨z, hr⟩ | ⟨z, hr⟩ | hr <;> obtain ⟨n, hv⟩ := val _ hr
  · exact hv.2.2.2.1
  · exact hv.2.2.2.2.1
  · exact hv.2.2.2.1

theorem time_unique {f : ℕ → ℝ} {s s' : ℝ≥0} (h : Tendsto f atTop (𝓝 (s : ℝ))) (h' : Tendsto f atTop (𝓝 (s' : ℝ))) : s = s' :=
  NNReal.coe_injective (tendsto_nhds_unique h h')

/-- The limiting time of a mark is its value. -/
theorem mark_time (S : Spot c P x m t C e a v) (T : Times c P x m e val) (h : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)) {lo hi : ℚ} {k : ℕ}
    (hy : Uses (reqs c) e (.mark lo hi k)) : (val (.mark lo hi k) : ℝ) = mosaicTime u (.mark lo hi k) ∧ lo < hi := by
  have hv := fun n => (uses_valid (S.run.run.real n) hy).1
  obtain ⟨H, g, -⟩ := S.run.run.base
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := P1159.seqData P x t H) g.scale
  refine ⟨tendsto_nhds_unique (T _ hy) ?_, (hv 0).2.1⟩
  have h1 := time_lim h (.mark lo hi k)
  have h2 : Tendsto (fun n => 1 / F05.peelingTime (P n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.sub h2) h1 ?_ ?_
  · filter_upwards [hT.eventually_gt_atTop 0] with n hn
    simp only [requestStep]
    have h3 := Nat.lt_floor_add_one (F05.peelingTime (P n) * mosaicTime (m n) (.mark lo hi k))
    rw [le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
    linarith
  · filter_upwards [hT.eventually_gt_atTop 0] with n hn
    simp only [requestStep]
    rw [div_le_iff₀ hn]
    exact (Nat.floor_le (mul_nonneg hn.le ((hv n).1.trans (hv n).2.2.1.le))).trans_eq (mul_comm _ _)

/-- The limiting time of a cut at a jump is a jump time of the route. -/
theorem jump_time (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} {y : MosaicTime} (hy : Uses (reqs c) e y)
    (hi : y = .beforeJump i ∨ y = .afterJump i) : ∃ (H : ∀ j, P1159.Placement (x j)) (I : ℕ → ℕ),
      P1374.At (P1159.seqData P x t H) () a v I (val y) ∧ G (path v) (val y) ≠ 0 ∧
      ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  obtain ⟨u, hu, -, -⟩ := S.run.marks
  have hs : ∀ n, (designatedStep (x n) (P n) (reqs c) (m n) e i).isSome := fun n => (uses_valid (S.run.run.real n) hy).2.2 i hi
  obtain ⟨I, τ, -, h1, h2, h3⟩ := P1374.designated_limit (p := P1159.seqData P x t H) (ω := ()) g (n := e) S.node S.spot
    (P1159.positive_of S.run.run.real) (m := u) (i := i) (by
      filter_upwards [hu] with n hn
      have := hs n
      rwa [designated_congr hn] at this)
  have h4 : ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n) := by
    filter_upwards [hu, h3] with n hn h5
    rw [designated_congr hn]; exact h5
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := P1159.seqData P x t H) g.scale
  have h5 : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (τ : ℝ)) := P1374.at_tendsto g S.node h2
  have h6 : Tendsto (fun j => 1 / F05.peelingTime (P j)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have h7 : val y = τ := by
    refine time_unique (T y hy) ?_
    rcases hi with rfl | rfl
    · refine h5.congr' ?_
      filter_upwards [h4] with n hn
      simp only [requestStep, hn, Option.getD_some]
    · have h8 := h5.add h6
      rw [add_zero] at h8
      refine h8.congr' ?_
      filter_upwards [h4] with n hn
      simp only [requestStep, hn, Option.map_some, Option.getD_some]
      push_cast; ring
  exact ⟨H, I, h7 ▸ h2, h7 ▸ h1, h4⟩

end CriticalFK.P1695
#print axioms CriticalFK.P1695.jump_time
