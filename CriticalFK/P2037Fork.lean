import CriticalFK.P2037Twin
import CriticalFK.P1904Nest

/-! P2037, part 4 (deterministic): **the time at which two targets of one disk are separated** (`Cut`, `exists_cut`). Before it the branches agree, at it they do not
(`cut_iff`), so it is symmetric; and two targets on one disk which is cut off are separated later (`cut_later`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S05 (rawCut quantumClock completeAt duration MarkedD Geometry PinchDisk bornRegion birthTime targetComponent rationalPoint parentTrace)
open S07 P1862 P474
open S10 (MarkSample heightGap)

section one
variable {d : MarkedD} {g : Geometry}

theorem target_nonempty (hd : P112.Marks d) (hg : P103.Tame g) (s : ℝ≥0) : (targetComponent d g s).Nonempty := by
  obtain ⟨-, ε, hε, h⟩ := P112.target_spec hd hg s
  obtain ⟨r, hr, hr1⟩ := exists_between (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))
  exact ⟨_, h r ⟨hr, hr1⟩⟩

/-- What is left at some time never lies inside a disk which is cut off. -/
theorem not_inside (hd : P112.Marks d) (hg : P103.Tame g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (t : ℝ≥0) :
    ¬ targetComponent d g t ⊆ bornRegion d g (rationalPoint n) := by
  intro h
  obtain ⟨-, h1, -, h2, -⟩ := P149.rawCut_component_data hx
  have hdis := P149.bornRegion_off_target h1 h2
  obtain ⟨z, hz⟩ := target_nonempty hd hg (max t (birthTime d g (rationalPoint n)).toNNReal)
  exact disjoint_left.1 hdis (h (P103.target_antitone d g (le_max_left _ _) hz)) (P103.target_antitone d g (le_max_right _ _) hz)

theorem region_open (hg : P103.Tame g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : IsOpen (bornRegion d g (rationalPoint n)) :=
  P112.comp_open (P104.trace_closed hg _) (P149.bornRegion_component (P149.rawCut_component_data hx).2.1)

theorem time_eq {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : x.time = (birthTime d g (rationalPoint n)).toNNReal :=
  P149.rawCut_capacity_time hx

/-- From the time of a cut on, the trunk stays in the closure of what is left there. -/
theorem trunk_after (S : Solid (d, g)) {s t : ℝ≥0} (hst : quantumClock 2 d g s ≤ t) (ht : (t : ℝ≥0∞) < duration 2 d g) :
    parentTrace d g (completeAt 2 d g t) ∈ closure (targetComponent d g s) := by
  have hd := S.fine.marks
  have hg : P103.Tame g := S.fine.fair.1
  by_contra hn
  have h1 : ∀ᶠ u in 𝓝 (completeAt 2 d g t), parentTrace d g u ∉ closure (targetComponent d g s) :=
    (P103.parentTrace_continuous d hg).continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset (a := completeAt 2 d g t)).1 (mem_nhdsWithin_of_mem_nhds h1)
  have hne : {r | (t : ℝ) < quantumClock 2 d g r}.Nonempty := by
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 ht
    refine ⟨r, ?_⟩
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hr
    exact Real.lt_toNNReal_iff_coe_lt.1 hr
  obtain ⟨r, hr, hrb⟩ := exists_lt_of_csInf_lt hne (show sInf {r | (t : ℝ) < quantumClock 2 d g r} < b from hb)
  obtain ⟨n, x, hx, h2, h3⟩ := S.dense t (quantumClock 2 d g r) t.2 hr (S.below r).le
  have h4 : x.time < r := lt_of_not_ge fun k => absurd (S.fine.mono k) (not_le.2 h3)
  have h5 : completeAt 2 d g t ≤ x.time := csInf_le (OrderBot.bddBelow _) h2
  refine hb' ⟨h5, h4.trans hrb⟩ ?_
  have h6 : s ≤ x.time := le_of_not_ge fun k => absurd ((S.fine.mono k).trans hst) (not_le.2 h2)
  obtain ⟨-, m1, -, m2, -⟩ := P149.rawCut_component_data hx
  have hcut := P112.birth_cut hd hg S.fine.fair.2 (P112.comp_sub (P149.bornRegion_component m1) m1).1 m1 m2
  have h7 : parentTrace d g x.time ∈ closure (targetComponent d g x.time) := by rw [time_eq hx]; exact hcut.end_mem
  exact closure_mono (P103.target_antitone d g h6) h7
end one

/-! ### Two branches -/

variable {m : MarkSample} {c : ℝ} {J : Fld dWin}

/-- The geometry of the branch to the target j. -/
def gm (m : MarkSample) (c : ℝ) (J : Fld dWin) (j : ℕ) : Geometry := S44.geo (c * heightGap) m.2.1 (m.2.2 j) J

/-- The disk number n which the branch i cuts off separates the target j: afterwards it is what is left for j. T is its quantum time. -/
structure Cut (m : MarkSample) (c : ℝ) (J : Fld dWin) (i j n : ℕ) (x : PinchDisk S05.D) (t T : ℝ≥0) : Prop where
  raw : rawCut 2 (P1904.mark i m) (gm m c J i) n = some x
  neg : x.positive = false
  same : S44.SameUntil m.2.1 (m.2.2 i) (m.2.2 j) (gm m c J i) (gm m c J j) x.time t
  region : bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n) = targetComponent (P1904.mark j m) (gm m c J j) t
  near : m.2.2 j ∈ closure (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n))
  time : (quantumClock 2 (P1904.mark i m) (gm m c J i) x.time).toNNReal = T

namespace Fan
variable (F : Fan m c J)
include F

theorem sol (j : ℕ) : Solid (P1904.mark j m, gm m c J j) := F.solid j
theorem marks (j : ℕ) : P112.Marks (P1904.mark j m) := (F.solid j).fine.marks
theorem fair (j : ℕ) : P100.Fair (gm m c J j) := (F.solid j).fine.fair
theorem ends (j : ℕ) : EndpointRegular (gm m c J j) := (F.solid j).fine.ends

/-- A disk with the target j on its rim is the one of the fork. -/
theorem cut_of_near {i j n : ℕ} (hij : i ≠ j) {x : PinchDisk S05.D} (hx : rawCut 2 (P1904.mark i m) (gm m c J i) n = some x)
    (hy : m.2.2 j ∈ closure (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n))) :
    ∃ t, Cut m c J i j n x t (quantumClock 2 (P1904.mark i m) (gm m c J i) x.time).toNNReal := by
  obtain ⟨h1, t, h2, h3⟩ := P1904.fork_at (d := P1904.mark i m) (e := P1904.mark j m) rfl (F.marks i) (F.marks j) (F.fair i) (F.fair j) rfl rfl
    (F.fork i j fun h => hij (F.inj h)) hx hy
  have h4 : x.chart '' IGBlueprint.D = bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n) := by
    obtain ⟨hcut, -, er⟩ := P100.raw_iff.1 hx
    rw [er]; exact (hcut.chart (F.marks i) (F.fair i)).bij.image_eq
  exact ⟨t, hx, h1, h2, h4.symm.trans h3, hy, rfl⟩

theorem exists_cut {i j : ℕ} (hij : i ≠ j) : ∃ n x t T, Cut m c J i j n x t T := by
  obtain ⟨n, x, hx, -, -, t, -, hC⟩ := F.fork i j fun h => hij (F.inj h)
  obtain ⟨hcut₀, hidx, er⟩ := P100.raw_iff.1 hx
  have hcut : P100.Cuts (P1904.mark i m) (gm m c J i) (rationalPoint n) := hcut₀
  have hx' : rawCut 2 (P1904.mark i m) (gm m c J i) n = some (P100.recd 2 (P1904.mark i m) (gm m c J i) (rationalPoint n)) :=
    P100.raw_iff.2 ⟨hcut, hidx, rfl⟩
  have hch : P112.Cht (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n)) x.chart := by rw [er]; exact hcut.chart (F.marks i) (F.fair i)
  have hy : m.2.2 j ∈ closure (bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n)) := by
    have := hch.bdry hC.1.2.1
    rwa [hC.2.1] at this
  obtain ⟨t', h⟩ := F.cut_of_near hij hx' hy
  exact ⟨n, _, t', _, h⟩

variable {i j n : ℕ} {x : PinchDisk S05.D} {t T : ℝ≥0}

/-- The common prefix before the separation, and the clock of the other branch at it. -/
theorem prefixes (C : Cut m c J i j n x t T) : ∃ φ : ℝ≥0 → ℝ≥0, φ x.time = t ∧
    (∀ r ≤ x.time, parentTrace (P1904.mark j m) (gm m c J j) (φ r) = parentTrace (P1904.mark i m) (gm m c J i) r) ∧
    ∀ r < x.time, ClockPrefix (P1904.mark i m) (P1904.mark j m) (gm m c J i) (gm m c J j) r φ := by
  obtain ⟨φ, hc, hm, h0, ht, hp⟩ := C.same
  have htrace : ∀ r ≤ x.time, parentTrace (P1904.mark j m) (gm m c J j) (φ r) = parentTrace (P1904.mark i m) (gm m c J i) r :=
    fun r hr => (hp r hr).1
  refine ⟨φ, ht, htrace, fun r hrs => ?_⟩
  obtain ⟨hcut, -, er⟩ := P100.raw_iff.1 C.raw
  have hc' := hc.mono (Icc_subset_Icc_right hrs.le)
  have hm' := hm.mono (Icc_subset_Icc_right hrs.le)
  have htr : ∀ v ≤ r, parentTrace (P1904.mark j m) (gm m c J j) (φ v) = parentTrace (P1904.mark i m) (gm m c J i) v := fun v hv => htrace v (hv.trans hrs.le)
  have hcol : S05.targetCollar (targetComponent (P1904.mark i m) (gm m c J i) r) (P1904.mark j m).2 := by
    refine P982.collar_of_closure (F.marks i) (F.fair i).1 hcut.sub
      (P149.bornRegion_before hcut.2.2.1 (by rw [← time_eq C.raw]; exact hrs)) C.near (F.marks j).2.1 ?_
    rintro ⟨v, hv, hve⟩
    exact P112.trace_ne (F.marks j) (F.fair j).1 (φ v) ((htr v hv.2).trans hve)
  exact ⟨F.marks i, F.marks j, (F.fair i).1, (F.fair j).1, F.ends i, F.ends j, rfl, hc', hm', h0, htr,
    fun v hv => targets_prefix (F.marks i) (F.fair i).1 (F.marks j) (F.fair j).1 hc' hm' h0 htr hcol hv, fun v hv => (hp v (hv.trans hrs.le)).2⟩

theorem cut_pos (C : Cut m c J i j n x t T) : 0 < T ∧ (T : ℝ≥0∞) < duration 2 (P1904.mark i m) (gm m c J i) := by
  have := (F.sol i).alive n x C.raw
  rw [← C.time]; exact ⟨Real.toNNReal_pos.2 this.1, this.2⟩

theorem time_coe (C : Cut m c J i j n x t T) : (T : ℝ) = quantumClock 2 (P1904.mark i m) (gm m c J i) x.time := by
  rw [← C.time]; exact Real.coe_toNNReal _ ((F.sol i).alive n x C.raw).1.le

/-- Before the separation the branches agree. -/
theorem before (C : Cut m c J i j n x t T) {H : ℝ≥0} (hH : H < T) :
    (H : ℝ≥0∞) < duration 2 (P1904.mark j m) (gm m c J j) ∧ AgreeB (br m c J i) (br m c J j) H := by
  obtain ⟨φ, -, -, hp⟩ := F.prefixes C
  have h1 : (H : ℝ) < quantumClock 2 (P1904.mark i m) (gm m c J i) x.time := by rw [← F.time_coe C]; exact hH
  have h0 : 0 < x.time := pos_iff_ne_zero.2 fun e => by
    rw [e, P114.clock_zero] at h1; exact absurd h1 (not_lt.2 H.2)
  have : (𝓝[<] x.time).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h2 : ∀ᶠ s in 𝓝[<] x.time, (H : ℝ) < quantumClock 2 (P1904.mark i m) (gm m c J i) s :=
    nhdsWithin_le_nhds ((F.sol i).cont.continuousAt.eventually (lt_mem_nhds h1))
  obtain ⟨s, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  obtain ⟨K, hK⟩ := F.tour i
  obtain ⟨K', hK'⟩ := F.tour j
  exact agree_of_prefix (hp s h4) rfl (F.sol i) (F.sol j) hK hK' h3

theorem piece_of (j : ℕ) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 (P1904.mark j m) (gm m c J j) n = some x) :
    ∃ σ, x.side = toBool σ ∧ pieceB (br m c J j) σ (quantumClock 2 (P1904.mark j m) (gm m c J j) x.time).toNNReal =
      bornRegion (P1904.mark j m) (gm m c J j) (rationalPoint n) := by
  have hn : (br m c J j).exploration.offspring n = some (S05.pinchChild 2 (P1904.mark j m) (gm m c J j) x) := by
    show (rawCut 2 (P1904.mark j m) (gm m c J j) n).map _ = _; rw [hx]; rfl
  obtain ⟨σ, h1, -⟩ := (F.sol j).fine.matched.1 n _ hn
  refine ⟨σ, h1.symm, (pieceB_of (F.sol j).fine.matched hn h1.symm).trans ?_⟩
  exact P468.pinchRun_image (F.marks j) (F.fair j) hn

/-- Every piece is one of the disks. -/
theorem of_piece (j : ℕ) {σ : S07.Side} {q : ℝ≥0} {k : PinchDisk S05.D} (hk : jumpComponent (br m c J j) q σ = some k) :
    ∃ n x, rawCut 2 (P1904.mark j m) (gm m c J j) n = some x ∧ k = S05.pinchChild 2 (P1904.mark j m) (gm m c J j) x ∧
      (quantumClock 2 (P1904.mark j m) (gm m c J j) x.time).toNNReal = q ∧ k.side = toBool σ ∧
      k.chart '' Metric.ball 0 1 = bornRegion (P1904.mark j m) (gm m c J j) (rationalPoint n) := by
  obtain ⟨n, h1, h2, h3⟩ := P229.component_mem hk
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 (P1904.mark j m) (gm m c J j) n).map (S05.pinchChild 2 _ _) = some k from h1)
  exact ⟨n, x, hx, rfl, h2, h3, P468.pinchRun_image (F.marks j) (F.fair j) h1⟩

/-- At the separation the pieces are different. -/
theorem apart (C : Cut m c J i j n x t T) : ∃ σ, pieceB (br m c J i) σ T ≠ pieceB (br m c J j) σ T := by
  obtain ⟨σ, -, h⟩ := F.piece_of i C.raw
  rw [C.time] at h
  refine ⟨σ, fun e => ?_⟩
  rw [h, C.region] at e
  have hne := target_nonempty (F.marks j) (F.fair j).1 t
  unfold pieceB at e
  cases hk : jumpComponent (br m c J j) T σ with
  | none => rw [hk] at e; exact hne.ne_empty e
  | some k =>
    rw [hk] at e
    obtain ⟨n', x', hx', -, -, -, h4⟩ := F.of_piece j hk
    exact not_inside (F.marks j) (F.fair j).1 hx' t (e.trans h4).le

theorem cut_iff (C : Cut m c J i j n x t T) {H : ℝ≥0} : AgreeB (br m c J i) (br m c J j) H ↔ H < T := by
  refine ⟨fun h => ?_, fun h => (F.before C h).2⟩
  by_contra k
  obtain ⟨σ, hσ⟩ := F.apart C
  exact hσ (((h T (not_lt.1 k)).2 σ).2 (F.cut_pos C).1).2

end Fan

theorem AgreeB.symm {b d : CriticalBranch} {H : ℝ≥0} (h : AgreeB b d H) : AgreeB d b H := fun q hq =>
  ⟨(h q hq).1.symm, fun σ => ⟨((h q hq).2 σ).1.symm, fun h0 => ⟨(((h q hq).2 σ).2 h0).1.symm, (((h q hq).2 σ).2 h0).2.symm⟩⟩⟩

theorem AgreeB.trans {b d e : CriticalBranch} {H : ℝ≥0} (h : AgreeB b d H) (h' : AgreeB d e H) : AgreeB b e H := fun q hq =>
  ⟨(h q hq).1.trans (h' q hq).1, fun σ => ⟨((h q hq).2 σ).1.trans ((h' q hq).2 σ).1, fun h0 =>
    ⟨(((h q hq).2 σ).2 h0).1.trans (((h' q hq).2 σ).2 h0).1, (((h q hq).2 σ).2 h0).2.trans (((h' q hq).2 σ).2 h0).2⟩⟩⟩

namespace Fan
variable (F : Fan m c J)
include F
variable {i j k n n' : ℕ} {x x' : PinchDisk S05.D} {t t' T T' : ℝ≥0}

/-- The time does not depend on the order. -/
theorem cut_symm (C : Cut m c J i j n x t T) (C' : Cut m c J j i n' x' t' T') : T = T' :=
  eq_of_forall_lt_iff fun _ => (F.cut_iff C).symm.trans (⟨AgreeB.symm, AgreeB.symm⟩ : _ ↔ _) |>.trans (F.cut_iff C')

/-- Two disks at one time are the same. -/
theorem cut_same (C : Cut m c J i j n x t T) (C' : Cut m c J i k n' x' t' T) : n = n' :=
  (F.sol i).one n n' x x' C.raw C'.raw ((F.time_coe C).symm.trans (F.time_coe C'))

/-- **Two targets which stay on one disk are separated later.** -/
theorem cut_later (hij : i ≠ j) (C : Cut m c J i j n x t T) (C' : Cut m c J i k n' x' t' T) {n₁ : ℕ} {x₁ : PinchDisk S05.D}
    {t₁ S : ℝ≥0} (D : Cut m c J j k n₁ x₁ t₁ S) : T < S := by
  rcases lt_trichotomy S T with h | h | h
  · exact absurd ((F.cut_iff D).1 (((F.cut_iff C).2 h).symm.trans ((F.cut_iff C').2 h))) (lt_irrefl _)
  · subst h
    obtain ⟨n₂, x₂, t₂, T₂, D'⟩ := F.exists_cut hij.symm
    obtain rfl := F.cut_symm C D'
    obtain rfl := F.cut_same C C'
    obtain rfl := F.cut_same D D'
    -- both disks are what is left for k at some time
    have h1 := not_inside (F.marks i) (F.fair i).1 C.raw t₂
    have h2 := not_inside (F.marks j) (F.fair j).1 D.raw t
    rw [← D'.region, D.region, C'.region] at h1
    rw [← C.region, C'.region, D.region] at h2
    rcases le_total t₁ t' with h | h
    · exact absurd (P103.target_antitone _ _ h) h2
    · exact absurd (P103.target_antitone _ _ h) h1
  · exact h

/-- The trunk never visits another target. -/
theorem trunk_ne (hij : i ≠ j) (q : ℝ≥0) (hq : (q : ℝ≥0∞) < duration 2 (P1904.mark i m) (gm m c J i)) :
    (br m c J i).exploration.geometry.trunk q ≠ m.2.2 j := by
  obtain ⟨n, x, t, T, C⟩ := F.exists_cut hij
  obtain ⟨φ, -, htr, -⟩ := F.prefixes C
  have hoff : ∀ r ≤ x.time, parentTrace (P1904.mark i m) (gm m c J i) r ≠ m.2.2 j := fun r hr h =>
    P112.trace_ne (F.marks j) (F.fair j).1 (φ r) ((htr r hr).trans h)
  show parentTrace (P1904.mark i m) (gm m c J i) (completeAt 2 (P1904.mark i m) (gm m c J i) q) ≠ _
  rcases lt_or_ge q T with h | h
  · refine hoff _ (csInf_le (OrderBot.bddBelow _) ?_)
    show (q : ℝ) < quantumClock 2 (P1904.mark i m) (gm m c J i) x.time
    rw [← F.time_coe C]; exact h
  · intro he
    have h1 := trunk_after (F.sol i) (s := x.time) (t := q) (by rw [← F.time_coe C]; exact h) hq
    rw [he] at h1
    -- near the target there is only the disk
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P104.trace_closed (d := P1904.mark i m) (F.fair i).1 x.time).isOpen_compl (m.2.2 j) (by
      rintro ⟨r, hr, e⟩; exact hoff r hr.2 e)
    have hcap : P104.cap (m.2.2 j) ε ⊆ bornRegion (P1904.mark i m) (gm m c J i) (rationalPoint n) := by
      obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 C.near ε hε
      have hcut := (P100.raw_iff.1 C.raw).1
      refine P104.comp_sub (P149.bornRegion_component (P149.rawCut_component_data C.raw).2.1) (P104.cap_convex _ _).isPreconnected ?_
        ⟨z, ⟨hcut.sub hz, by rwa [Metric.mem_ball, dist_comm]⟩, hz⟩
      rw [← time_eq C.raw]
      exact fun z hz => ⟨hz.1, hball hz.2⟩
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h1 ε hε
    obtain ⟨-, m1, -, m2, -⟩ := P149.rawCut_component_data C.raw
    have hdis := P149.bornRegion_off_target m1 m2
    rw [← time_eq C.raw] at hdis
    have hzD : z ∈ IGBlueprint.D := (P112.comp_sub (P112.target_spec (F.marks i) (F.fair i).1 x.time).1 hz).1
    exact disjoint_left.1 hdis (hcap ⟨hzD, by rwa [Metric.mem_ball, dist_comm]⟩) hz

end Fan
end CriticalFK.P2037
#print axioms CriticalFK.P2037.Fan.trunk_ne
