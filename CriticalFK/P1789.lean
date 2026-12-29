import CriticalFK.P1695Plan
import CriticalFK.P1192Side
import CriticalFK.P1697Route
import CriticalFK.P881Base

/-! P1789: `P1695.Gap3`: a designated bridge is the same jump in two runs with one cut. Size: the axis `.bridge i` of the cut. Side: the code shows it in
its ports (`P1192.side_eq`, compiled earlier), so neither `Low` nor `P1695.Gap2` nor the transports are used. The jump of the route is the limit of
the change of the two side lengths at the designated step (`P1644.lim_before`, `P1644.lim_after`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1789
open I01 S08 P1153 P1163 P560 P1695 P1644

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

/-- The coordinate of a side. -/
def ix : F14.Side → Fin 2
  | .left => 0
  | .right => 1

/-- A jump of the route, one side at a time. -/
theorem leap_apply (v : S12.PrimaryNode) {τ : ℝ≥0} (h : 0 < τ) (k : Fin 2) :
    leap (path v) τ k = sw v k τ - Function.leftLim (sw v k) τ := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  obtain ⟨l, hl⟩ := (path v).cadlag.tendsto_nhdsLT τ
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u k) := by fun_prop
  have h1 : Function.leftLim (sw v k) τ = l k := tendsto_nhds_unique (P1311.cd_left (path v) k τ) ((h0.tendsto l).comp hl)
  rw [h1, leap, P1695.left_lim (path v) h hl]
  rfl

/-- The place of the size of the bridge i among the axes. -/
def slot (c : FiniteChartCode) (i : ℕ) : ℕ := c.key.schema.first.idxOf (.bridge i)

/-- The axis of a designated bridge is its size over the scale. -/
theorem axis_eq {i : ℕ} {κ : ℚ} (hr : (reqs c)[i]? = some (.bridge e κ)) {x : PalmSample} {P : ℝ} {m : MosaicMarks} {p : MosaicPiece x}
    (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) {ev s j} (he : p.events = [ev]) (hs : ev.step = .bridge s j) :
    (finiteChartCut c x P m).1.1 (slot c i) = (j : ℝ) / P := by
  have hm : S12.CoordinateKey.bridge i ∈ c.key.schema.first :=
    P881.key_mem (r := .bridge e κ) hr (by simp [requestCoordinates]) (by simp)
  have hi : slot c i < c.key.schema.first.length := List.idxOf_lt_length_iff.2 hm
  have hk : c.key.schema.first[(⟨slot c i, hi⟩ : Fin c.key.schema.first.length)] = .bridge i := List.getElem_idxOf hi
  change (if h : slot c i < c.key.schema.first.length then ((chartCoordinates c.key x P m).Y ⟨slot c i, h⟩ : ℝ) / P else 0) = _
  rw [dite_eq_left hi]
  simp only [chartCoordinates]
  rw [hk]
  simp [mosaicFirstValue, hp, he, hs]

/-- A bridge takes its slots from its own side. -/
theorem change_eq {b b' : SideLengths} {s : F14.Side} {j : ℕ} (h : lengthStep b (.bridge s j) = some b') (k : Fin 2) :
    (P1311.sd b' k : ℝ) - P1311.sd b k = if k = ix s then -((j : ℝ) + 2) else 0 := by
  simp only [lengthStep] at h
  split_ifs at h with h1
  cases h
  cases s <;> fin_cases k <;> simp_all [P1311.sd, SideLengths.set, SideLengths.get, ix]
  all_goals rw [Nat.sub_sub, Nat.cast_sub h1]; push_cast; ring

/-- **The jump of a designated bridge** is read from its axis and its side. -/
theorem bridge_leap (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} (hu : Uses (reqs c) e (.beforeJump i)) {κ : ℚ}
    (hr : (reqs c)[i]? = some (.bridge e κ)) {s : F14.Side}
    (hs : ∀ n p, (finiteMosaicPieces (x n) (P n) c.key.requests (m n))[i]? = some p → ∀ ev s' j, p.events = [ev] → ev.step = .bridge s' j → s' = s)
    (k : Fin 2) : leap (path v) (val (.beforeJump i)) k = if k = ix s then -C.1.1 (slot c i) else 0 := by
  obtain ⟨H, I, hI, h0, hd⟩ := jump_time S T hu (.inl rfl)
  obtain ⟨H₀, g, -⟩ := S.run.run.base
  have hl := P1697.jump_life S.run.run S.node h0
  have hpos : 0 < val (.beforeJump i) := pos_iff_ne_zero.2 fun h => h0 (by rw [h]; exact P1697.G_zero v)
  have hP : Tendsto P atTop atTop := g.scale
  have t1 := P1374.at_tendsto (p := P1159.seqData P x t H₀) (ω := ()) g S.node hI
  have t2 : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (val (.beforeJump i))) := by
    have h3 := t1.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop (p := P1159.seqData P x t H₀) g.scale))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]; rfl
  have l1 := lim_before (p := P1159.seqData P x t H₀) (ω := ()) g S.node hl h0 hI le_rfl t1 (.of_forall fun _ => le_rfl) k
  have l2 := lim_after (p := P1159.seqData P x t H₀) (ω := ()) g S.node hl h0 hI le_rfl t2 (.of_forall fun j => Nat.lt_succ_self _) k
  have ax : Tendsto (fun n => (finiteChartCut c (x n) (P n) (m n)).1.1 (slot c i)) atTop (𝓝 (C.1.1 (slot c i))) :=
    tendsto_pi_nhds.1 S.run.run.cut.fst_nhds.fst_nhds _
  have r1 : Tendsto (fun n => if k = ix s then -((finiteChartCut c (x n) (P n) (m n)).1.1 (slot c i) + 2 / P n) else 0) atTop
      (𝓝 (if k = ix s then -C.1.1 (slot c i) else 0)) := by
    split_ifs
    · simpa using (ax.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)).neg
    · exact tendsto_const_nhds
  rw [leap_apply v hpos]
  refine tendsto_nhds_unique (l2.sub l1) (r1.congr' ?_)
  filter_upwards [hd, S.spot] with n h1 h2
  obtain ⟨p, z, ev, s', j, p1, p2, -, -, p3, -, p4, p5⟩ := P1192.bridge_data (S.run.run.real n) (t := i) hr
  obtain rfl := hs n p p1 ev s' j p3 p4
  have p6 := P1159.piece_at (x := x n) (P := P n) (m := m n) hr
  obtain rfl := Option.some.inj (p1.symm.trans p6)
  have p7 := desig (x := x n) (P := P n) (m := m n) hr rfl rfl (P1159.valid_at S.run.run.real hr n)
  rw [Option.some.inj (p7.symm.trans h1), P1374.trace_same h2] at p5
  cases hc : finiteCaller (x n) a with
  | none => simp [requestTrace, hc] at p5
  | some d =>
    have p8 : (callerTrace (x n).2.1 d)[I n]? = some ev := by simpa [requestTrace, hc] using p5
    have p9 := sides_step (x n).2.1 d p8
    rw [p4] at p9
    have q := change_eq p9 k
    rw [axis_eq hr p1 p3 p4]
    change _ = (P1311.sd (P1311.fs (x n) a (I n + 1)) k : ℝ) / P n - (P1311.sd (P1311.fs (x n) a (I n)) k : ℝ) / P n
    rw [P1311.fs_some hc, P1311.fs_some hc, ← sub_div, q]
    split_ifs <;> ring

/-- **A designated bridge is the same jump in both runs.** -/
theorem Gap3_of : CriticalFK.P1695.Gap3 := by
  intro _ _ _ c e P x m P' x' m' t t' C f f' v v' val val' _ S S' T T' i hu κ hr
  obtain ⟨p, z, ev, s, j, p1, -, -, -, p3, -, p4, -⟩ := P1192.bridge_data (S.run.run.real 0) (t := i) hr
  have key : ∀ {y : PalmSample} {Q : ℝ} {w : MosaicMarks}, c.Realized y Q w → ∀ p', (finiteMosaicPieces y Q c.key.requests w)[i]? = some p' →
      ∀ ev' s' j', p'.events = [ev'] → ev'.step = .bridge s' j' → s' = s := fun h p' h1 ev' s' j' h2 h3 =>
    P1192.side_eq h (S.run.run.real 0) (t := i) hr h1 p1 (by rw [h2]; rfl) (by rw [p3]; rfl) h3 p4
  ext k
  rw [bridge_leap S T hu hr (fun n => key (S.run.run.real n)) k, bridge_leap S' T' hu hr (fun n => key (S'.run.run.real n)) k]

end CriticalFK.P1789
#print axioms CriticalFK.P1789.Gap3_of
