import CriticalFK.P2047Carry
import CriticalFK.P2047Where

/-! P2047, one sweep at one sample (`Strand`): the window of its caller and what the axes show. The number of its cells grows; a fraction without a jump is `Both`;
the step at which an entry is cut off (`step_cut`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 S08 P966 P1153 P1159 P594 P1693 P1772 P1856 P2142
open P2129 (Num pc)
open P2138 (placeIn kindsOf)

/-- One sweep of the block at one sample. -/
structure Strand (C : Case) (s : C.Ω × MosaicMarks) (N k i : ℕ) (n : S12.Address) (y z : MosaicTime) (a : S12.Address) (v : S12.PrimaryNode) (s₀ u₀ : ℝ≥0) : Prop where
  set : Setting C s N
  spot : Anchored (late C s N) ()
  num : Num (C.scene 0 s) k i (.sweep n y z)
  frame : Frame (late C s N) () a v (first C s N n y) (first C s N n z) s₀ u₀
  follow : P873.Follows (late C s N) () n a
  time : (C.L.cut C.c s).1.2.1 (sweepRank (mosaicRequests C.c.key.requests) i) = (u₀ : ℝ) - s₀
  path : (C.L.cut C.c s).1.2.2 (sweepRank (mosaicRequests C.c.key.requests) i) = cutPath (path v) s₀ u₀
  long : ∀ᶠ j in atTop, first C s N n z j ≤ (requestTrace (C.x.primary.finite (j + N) s.1) a).length

theorem strand_of {C : Case} {s : C.Ω × MosaicMarks} {N k i : ℕ} {n y z} (K : Setting C s N) (Sp : P1471.Spot C.x.primary s.1)
    (H : Num (C.scene 0 s) k i (.sweep n y z)) : ∃ a v s₀ u₀, Strand C s N k i n y z a v s₀ u₀ := by
  obtain ⟨a, v, s₀, u₀, h1, h2, h3, h4, h5⟩ := sweep_frame K.line.track K.run (fun j => C.x.primary.placement s.1 (j + N)) H.2
  exact ⟨a, v, s₀, u₀, K, anchored_late Sp, H, h1, h2, h3, h4, h5⟩

variable {C : Case} {s : C.Ω × MosaicMarks} {N k i : ℕ} {n : S12.Address} {y z : MosaicTime} {a : S12.Address} {v : S12.PrimaryNode} {s₀ u₀ : ℝ≥0}
  (Z : Strand C s N k i n y z a v s₀ u₀)
include Z

theorem Strand.count : ∀ᶠ j in atTop, count (C.scene (j + N) s) k = first C s N n z j - first C s N n y j := count_frame Z.num Z.follow Z.long

theorem Strand.grows : Tendsto (fun j => P2047.count (C.scene j s) k) atTop atTop :=
  (tendsto_add_atTop_iff_nat N).1 ((Z.frame.at_top Z.set.fine.base).congr' (Z.count.mono fun _ hj => hj.symm))

/-- **A fraction without a jump.** -/
theorem Strand.both {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hj : 0 < r → r < 1 → G (P1153.path v) (timeOf s₀ u₀ r) = 0) : Both C s k r := by
  intro ε hε
  obtain ⟨ε', hε', K⟩ := carry Z.num Z.follow hε
  obtain ⟨u, u', h2, h3, q, hq⟩ := both_steps Z.frame Z.set.fine Z.spot h0 h1 hj hε'
  refine ⟨u, u', h2, h3, chart C s q, K (fun j => ⌊(u : ℝ) * P2047.count (C.scene j s) k⌋₊) (fun j => ⌊((min u' 1 : ℚ) : ℝ) * P2047.count (C.scene j s) k⌋₊) q ?_⟩
  filter_upwards [hq, Z.count] with j h4 h5
  simp only [h5]
  exact h4

/-- The step at the fraction r. -/
theorem Strand.near {r : ℝ} (h0 : 0 < r) {I : ℕ → ℕ} (hI : P1374.At (late C s N) () a v I (timeOf s₀ u₀ r)) :
    (∀ᶠ j in atTop, first C s N n y j ≤ I j) ∧ Tendsto (fun j => ((I j - first C s N n y j : ℕ) : ℝ) / P2047.count (C.scene (j + N) s) k) atTop (𝓝 r) := by
  have g := Z.set.fine.base
  have h1 := P1374.at_tendsto g Z.frame.node hI
  have h2 := Z.frame.end₁.tendsto g Z.frame.node
  have hlt : (s₀ : ℝ) < timeOf s₀ u₀ r := by
    have := time_lt Z.frame.lt le_rfl h0
    rw [time_zero] at this; exact_mod_cast this
  have h3 := P1374.lt_ev g tendsto_id h2 h1 hlt
  refine ⟨h3.mono fun j hj => hj.le, ?_⟩
  have hD : (u₀ : ℝ) - s₀ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 Z.frame.lt)).ne'
  have h4 := (h1.sub h2).div (Z.frame.length g) hD
  rw [time_coe Z.frame.lt h0.le, add_sub_cancel_left, mul_div_cancel_right₀ _ hD] at h4
  refine h4.congr' ?_
  filter_upwards [h3, Z.count, (P1153.T_atTop g.scale).eventually_gt_atTop 0] with j h5 h6 h7
  have h5 : first C s N n y j ≤ I j := le_of_lt h5
  rw [h6, Nat.cast_sub h5]
  change ((I j : ℝ) / T (late C s N) j - (first C s N n y j : ℝ) / T (late C s N) j) / (((first C s N n z j - first C s N n y j : ℕ) : ℝ) / T (late C s N) j) = _
  rw [← sub_div, div_div_div_cancel_right₀ h7.ne']

/-- **The step which cuts off an entry.** -/
theorem Strand.step_cut {e q : ℕ} {I : ℕ → ℕ} (hF : ∀ᶠ j in atTop, (C.scene j s).Fit)
    (hst : Stands (C.x.primary.limit s.1).tree (C.L.cut C.c s) C.b e (P873.child a q))
    (hO : P873.child a q ∈ Own (C.x.primary.limit s.1).tree ((C.L.cut C.c s).1.2.2 (sweepRank (mosaicRequests C.c.key.requests) i)))
    (hk : ∀ᶠ j in atTop, ∃ e d, (requestTrace (C.x.primary.finite (j + N) s.1) a)[I j]? = some e ∧ finiteCaller (C.x.primary.finite (j + N) s.1) a = some d ∧
      finiteCaller (C.x.primary.finite (j + N) s.1) (P873.child a q) = some (detachedCaller (C.x.primary.finite (j + N) s.1).2.1 d e)) :
    ∀ᶠ j in atTop, CutBy (C.scene (j + N) s) k e (I j - first C s N n y j) := by
  have R := Z.set.run
  have hr : (mosaicRequests C.c.key.requests)[i]? = some (.sweep n y z) := Z.num.2
  filter_upwards [there R (P873.child a q), hst.at_ R, hst.flag R, hk, Z.follow, (P1471.shift_ev (Q := fun j => (C.scene j s).Fit) N).2 hF] with j h0 h1 ⟨h2, σ, h3, h4⟩ ⟨ev, d, k1, k2, k3⟩ h5 hF
  have h5 : mosaicCaller (C.x.primary.finite (j + N) s.1) n = finiteCaller (C.x.primary.finite (j + N) s.1) a := h5
  set A := actualBlockAtom C.c C.b (C.x.primary.finite (j + N) s.1) (C.x.primary.scale (j + N)) s.2 with hA
  obtain rfl := own_one R (layout_rank (R.real 0) (List.mem_of_getElem? h3)) ⟨i, n, y, z, hr, rfl⟩ h4 hO
  rw [k3] at h1 h0
  rw [osz_kid] at h0
  simp only [cutEntry, blockEntry] at h1
  rw [← hA] at h1
  split_ifs at h1 with c1
  obtain ⟨σ', c2, c3⟩ := Option.bind_eq_some_iff.1 h1
  obtain rfl := Option.some.inj (c2.symm.trans h3)
  obtain ⟨p, c4, c5⟩ := Option.bind_eq_some_iff.1 c3
  have g6 := P865.sweep_value (x := C.x.primary.finite (j + N) s.1) (P := C.x.primary.scale (j + N)) (m := s.2) hr rfl
  obtain rfl := Option.some.inj (g6.symm.trans c4)
  obtain ⟨ca, c6, c7⟩ := Option.bind_eq_some_iff.1 c5
  obtain ⟨ev', c8, c9⟩ := Option.bind_eq_some_iff.1 c7
  have c6 : mosaicCaller (C.x.primary.finite (j + N) s.1) n = some ca := c6
  obtain rfl : ca = d := Option.some.inj (c6.symm.trans (h5.trans k2))
  have c9 := Option.some.inj c9
  have c8 : ((((mosaicTrace (C.x.primary.finite (j + N) s.1) n).drop (first C s N n y j)).take (first C s N n z j - first C s N n y j)))[(blockDiskAt A e).2.2.2]? = some ev' := c8
  rw [List.getElem?_take] at c8
  split_ifs at c8
  rw [List.getElem?_drop, P1374.trace_same h5] at c8
  have ht : requestTrace (C.x.primary.finite (j + N) s.1) a = callerTrace (C.x.primary.finite (j + N) s.1).2.1 ca := by simp [requestTrace, k2]
  rw [ht] at c8 k1
  have key : first C s N n y j + (blockDiskAt A e).2.2.2 = I j := (P1153.step_unique k1 c8 h0 c9.symm).symm
  obtain ⟨k', i', _, _, _, g1, g2, g3, g5⟩ := P2138.sweep_place (S := C.scene (j + N) s) hF h3
  have g7 : P2138.sweepOf C.c.key.requests i = some (sweepRank (mosaicRequests C.c.key.requests) i) := by simp [P2138.sweepOf, hr, MosaicRequest.isSweep]
  have g3 : (mosaicRequests C.c.key.requests)[i']? = _ := g3
  have g8 : P2138.sweepOf C.c.key.requests i' = some (sweepRank (mosaicRequests C.c.key.requests) i') := by simp [P2138.sweepOf, g3, MosaicRequest.isSweep]
  obtain rfl : i' = i := P2138.sweepOf_inj g8 (g7.trans (congrArg some g5))
  obtain rfl : k' = k := K19.member_unique hF g2 Z.num.1
  refine ⟨(blockDiskAt A e).1, (blockDiskAt A e).2.2.1, ?_, (P2138.kinds_number _).symm ▸ g1⟩
  have e1 : P2138.rawDisks (C.scene (j + N) s).data.2 = blockDisks A := P2138.raw_disks A
  rw [e1, ← key, Nat.add_sub_cancel_left, ← h2]
  have e2 := List.getElem?_eq_getElem (not_le.1 c1)
  rw [e2]
  unfold blockDiskAt
  rw [e2]; rfl
end CriticalFK.P2047
#print axioms CriticalFK.P2047.Strand.step_cut
