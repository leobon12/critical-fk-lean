import CriticalFK.P1991Cuts
import CriticalFK.P1991Extend
import CriticalFK.P1860Cut

/-! P1991: **one scalar field, two real fields: the same branch up to the clock** (`same_run`). Two parents have corresponding marks and one scalar field, seen through an automorphism A of the disk; the
real fields are arbitrary. Their branches cut off the same disks in the same order (`P1991Cuts`); the times of the cuts are dense; so an increasing change of time takes one branch to the other. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S05
open IGBlueprint (dWin)
open S04 (DiskAut autMap)
open S07 (branchPath sideJump IsJump jumpComponent toBool MatchedJumps cutReadout Side)
open P231 (GoodNode gm mv)

/-- A branch whose cuts have dense times, and whose completed graph stops at each cut (the capacity time of the cut). -/
structure Ready (d : MarkedD) (b : S07.CriticalBranch) : Prop where
  nice : P1860.NiceRun b
  dense : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < b.exploration.lifetime → ∃ u ∈ Ioo s t, ∃ σ, IsJump (branchPath b) (u,σ)
  back : ∃ g, b = cutReadout 2 (d,g) ∧ ∀ n x, rawCut 2 d g n = some x → completeAt 2 d g (quantumClock 2 d g x.time).toNNReal = x.time

/-- The branch b', seen through A, is the branch b with the change of time Θ. -/
structure SameRun (A : DiskAut) (b b' : S07.CriticalBranch) (Θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  life : ∀ u : ℝ≥0, ((Θ u : ℝ≥0) : ℝ≥0∞) < b'.exploration.lifetime ↔ (u : ℝ≥0∞) < b.exploration.lifetime
  track : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.exploration.lifetime → ‖b'.exploration.geometry.trunk (Θ u)‖ ≤ 1 ∧ autMap A (b'.exploration.geometry.trunk (Θ u)) = b.exploration.geometry.trunk u
  jump : ∀ (u : ℝ≥0) σ, 0 < u → (u : ℝ≥0∞) < b.exploration.lifetime →
    (0 < sideJump (branchPath b') σ (Θ u) ↔ 0 < sideJump (branchPath b) σ u) ∧ (sideJump (branchPath b') σ (Θ u) < 0 ↔ sideJump (branchPath b) σ u < 0)
  cut : ∀ (u : ℝ≥0) σ, IsJump (branchPath b) (u,σ) → ∃ c c', jumpComponent b u σ = some c ∧ jumpComponent b' (Θ u) σ = some c' ∧
    autMap A '' (c'.chart '' Metric.ball 0 1) = c.chart '' Metric.ball 0 1

theorem toBool_inj {a b : Side} (h : toBool a = toBool b) : a = b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The only set with the property P. -/
def onlySet (P : Set ℂ → Prop) : Set ℂ := if h : ∃! U, P U then h.exists.choose else ∅

theorem birth_full {d : MarkedD} {g g' : Geometry} (h : parentTrace d g = parentTrace d g') (q : ℂ) : birthTime d g q = birthTime d g' q := by
  have e : targetComponent d g = targetComponent d g' := funext fun s => by
    have e1 : IsTargetComponent d g s = IsTargetComponent d g' s := funext fun U => by unfold IsTargetComponent complementAt; rw [h]
    exact congrArg onlySet e1
  have key : ∀ g, birthTime d g q = sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' {s | q ∉ targetComponent d g s}) := fun g => by rw [sInf_image']; rfl
  rw [key, key, e]

theorem raw_time {d : MarkedD} {g : Geometry} {n : ℕ} {x : PinchDisk S05.D} (h : rawCut 2 d g n = some x) : x.time = (birthTime d g (rationalPoint n)).toNNReal := by
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 h; rfl
theorem raw_root {d : MarkedD} {g : Geometry} {n : ℕ} {x : PinchDisk S05.D} (h : rawCut 2 d g n = some x) : x.root = parentTrace d g x.time := by
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 h; rfl

/-- The quantum time of a cut. -/
def qt (d : MarkedD) (g : Geometry) (x : PinchDisk S05.D) : ℝ≥0 := (quantumClock 2 d g x.time).toNNReal

section One
variable {d : MarkedD} {b : S07.CriticalBranch} {g : Geometry}

/-- The clause `back` does not depend on the geometry which represents the branch. -/
theorem Ready.stops (h : Ready d b) (e : b = cutReadout 2 (d,g)) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : completeAt 2 d g (qt d g x) = x.time := by
  obtain ⟨g₀, e₀, h0⟩ := h.back
  have e1 : cutReadout 2 (d,g) = cutReadout 2 (d,g₀) := e.symm.trans e₀
  have hf : parentTrace d g = parentTrace d g₀ := congrArg (fun b : S07.CriticalBranch => b.exploration.geometry.full) e1
  have hc : completeAt 2 d g = completeAt 2 d g₀ := congrArg (fun b : S07.CriticalBranch => b.exploration.geometry.complete) e1
  have ho : (rawCut 2 d g n).map (pinchChild 2 d g) = (rawCut 2 d g₀ n).map (pinchChild 2 d g₀) :=
    congrArg (fun b : S07.CriticalBranch => b.exploration.offspring n) e1
  rw [hx] at ho
  obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 ho.symm
  have ht : qt d g₀ y = qt d g x := congrArg PinchDisk.time hyx
  have := h0 n y hy
  rw [raw_time hx, birth_full hf, ← raw_time hy, ← this, hc, ← ht]; rfl

theorem child_of (e : b = cutReadout 2 (d,g)) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : b.exploration.offspring n = some (pinchChild 2 d g x) := by
  subst e
  show (rawCut 2 d g n).map _ = _
  rw [hx]; rfl

theorem of_child (e : b = cutReadout 2 (d,g)) {n : ℕ} {c : PinchDisk S05.D} (hc : b.exploration.offspring n = some c) : ∃ x, rawCut 2 d g n = some x ∧ c = pinchChild 2 d g x := by
  subst e
  obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
  exact ⟨x, h1, h2.symm⟩

/-- The child of a matched jump. -/
theorem component_eq (hM : MatchedJumps b) {n : ℕ} {c : PinchDisk S05.D} (hc : b.exploration.offspring n = some c) {t : ℝ≥0} {a : Side} (h1 : c.time = t) (h2 : c.side = toBool a)
    (hj : IsJump (branchPath b) (t,a)) : jumpComponent b t a = some c := by
  have hx : ∃ n c, b.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool a := ⟨n, c, hc, h1, h2⟩
  have e : Nat.find hx = n := (hM.2 (t,a) hj).unique (Nat.find_spec hx) ⟨c, hc, h1, h2⟩
  unfold jumpComponent
  rw [dite_eq_left hx, e, hc]

/-- A cut is a jump at its quantum time. -/
theorem jump_of (hM : MatchedJumps b) (e : b = cutReadout 2 (d,g)) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    ∃ a, toBool a = x.side ∧ IsJump (branchPath b) (qt d g x,a) ∧ (x.positive = true ↔ 0 < sideJump (branchPath b) a (qt d g x)) ∧
      jumpComponent b (qt d g x) a = some (pinchChild 2 d g x) := by
  obtain ⟨a, h1, h2, -, h3⟩ := hM.1 n _ (child_of e hx)
  exact ⟨a, h1, h2, h3, component_eq hM (child_of e hx) rfl h1.symm h2⟩

/-- A jump is a cut. -/
theorem cut_of (hM : MatchedJumps b) (e : b = cutReadout 2 (d,g)) {t : ℝ≥0} {a : Side} (hj : IsJump (branchPath b) (t,a)) :
    ∃ n x, rawCut 2 d g n = some x ∧ qt d g x = t ∧ x.side = toBool a := by
  obtain ⟨n, ⟨c, h1, h2, h3⟩, -⟩ := hM.2 (t,a) hj
  obtain ⟨x, hx, rfl⟩ := of_child e h1
  exact ⟨n, x, hx, h2, h3⟩

/-- **Quantum time and capacity time have the same order at the cuts.** -/
theorem order (h : Ready d b) (hM : MatchedJumps b) (e : b = cutReadout 2 (d,g)) {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hy : rawCut 2 d g m = some y) :
    qt d g x < qt d g y ↔ x.time < y.time := by
  have key : ∀ {n m : ℕ} {x y : PinchDisk S05.D}, rawCut 2 d g n = some x → rawCut 2 d g m = some y → x.time < y.time → qt d g x < qt d g y := fun {n m x y} hx hy hlt => by
    by_contra k
    obtain ⟨a, -, hj, -⟩ := jump_of hM e hx
    have hl : (qt d g x : ℝ≥0∞) < duration 2 d g := by have := hj.2.1; subst e; exact this
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hl
    have hne : {s | (qt d g x : ℝ) < quantumClock 2 d g s}.Nonempty := ⟨s, by
      rw [← ENNReal.ofReal_coe_nnreal] at hs
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hs⟩
    have h1 : completeAt 2 d g (qt d g y) ≤ completeAt 2 d g (qt d g x) :=
      csInf_le_csInf (OrderBot.bddBelow _) hne fun s hs => lt_of_le_of_lt (NNReal.coe_le_coe.2 (not_lt.1 k)) hs
    rw [h.stops e hx, h.stops e hy] at h1
    exact absurd hlt (not_lt.2 h1)
  refine ⟨fun hl => ?_, key hx hy⟩
  rcases lt_trichotomy x.time y.time with k | k | k
  · exact k
  · unfold qt at hl; rw [k] at hl; exact absurd hl (lt_irrefl _)
  · exact absurd hl (key hy hx k).asymm

theorem trunk_cut (h : Ready d b) (e : b = cutReadout 2 (d,g)) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    b.exploration.geometry.trunk (qt d g x) = x.root := by
  have h1 := h.stops e hx
  subst e
  show parentTrace d g (completeAt 2 d g (qt d g x)) = _
  rw [h1, raw_root hx]
end One

/-- **The same branch up to the clock.** -/
theorem same_run {c : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : IGBlueprint.Fld dWin} (G : GoodNode c d J) (G' : GoodNode c d' J') (R : Ready d (S44.branchInField d c J))
    (R' : Ready d' (S44.branchInField d' c J')) (hJ : J' = mv A J) (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2) :
    ∃ Θ, SameRun A (S44.branchInField d c J) (S44.branchInField d' c J') Θ := by
  obtain ⟨ρ, hρ, hz, D₂, k⟩ := exists_cov G.marks G'.marks hs ht
  have sim : P231.Similar (ρ ^ 2).toNNReal (gm c d J) (gm c d' J') := by
    have e := P231.chord_dil G.marks G'.marks hρ hz c J
    have h2 := G'.scale
    rw [hJ, e] at h2
    have := P231.similar_of_scale hρ G.scale h2
    unfold gm
    rw [S44.geometry_eq _ _ _ _ G.marks, S44.geometry_eq _ _ _ _ G'.marks, hJ, e]
    exact this
  set b := S44.branchInField d c J with hb
  set b' := S44.branchInField d' c J' with hb'
  set g := gm c d J with hg
  set g' := gm c d' J' with hg'
  have s1 := G.sound.regap G.proper
  have s2 := G'.sound.regap G'.proper
  have scl : P100.Scaled _ (P231.regap g) (P231.regap g') := sim.scaled
  have M : MatchedJumps b := G.matched
  have M' : MatchedJumps b' := G'.matched
  have e : b = cutReadout 2 (d,g) := rfl
  have e' : b' = cutReadout 2 (d',g') := rfl
  have r1 : rawCut 2 d (P231.regap g) = rawCut 2 d g := P231.cut_regap G.proper
  have r2 : rawCut 2 d' (P231.regap g') = rawCut 2 d' g' := P231.cut_regap G'.proper
  have part : ∀ {n x}, rawCut 2 d g n = some x → ∃ n' x', rawCut 2 d' g' n' = some x' ∧ Linked A (ρ ^ 2).toNNReal x x' := fun {n x} hx => by
    rw [← r1] at hx
    obtain ⟨n', x', h1, h2⟩ := partner k scl s1.fin s2.fin hx
    exact ⟨n', x', by rw [← r2]; exact h1, h2⟩
  have part' : ∀ {n' x'}, rawCut 2 d' g' n' = some x' → ∃ n x, rawCut 2 d g n = some x ∧ Linked A (ρ ^ 2).toNNReal x x' := fun {n' x'} hx => by
    rw [← r2] at hx
    obtain ⟨n, x, h1, h2⟩ := partner_back k scl s1.fin s2.fin hx
    exact ⟨n, x, by rw [← r1]; exact h1, h2⟩
  have cp : 0 < (ρ ^ 2).toNNReal := scl.pos
  let P : Set (ℝ≥0 × ℝ≥0) := {p | ∃ n x n' x', rawCut 2 d g n = some x ∧ rawCut 2 d' g' n' = some x' ∧ Linked A (ρ ^ 2).toNNReal x x' ∧ p = (qt d g x,qt d' g' x')}
  have mono : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 ↔ p.2 < q.2 := by
    rintro _ ⟨n, x, n', x', x1, x2, x3, rfl⟩ _ ⟨m, y, m', y', y1, y2, y3, rfl⟩
    show qt d g x < qt d g y ↔ qt d' g' x' < qt d' g' y'
    rw [order R M e x1 y1, order R' M' e' x2 y2, x3.time, y3.time]
    exact mul_lt_mul_iff_right₀ cp
  have fin1 : b.exploration.lifetime ≠ ⊤ := R.nice.dies.ne
  have fin2 : b'.exploration.lifetime ≠ ⊤ := R'.nice.dies.ne
  have lt1 : ∀ u : ℝ≥0, u < b.exploration.lifetime.toNNReal ↔ (u : ℝ≥0∞) < b.exploration.lifetime := fun u => by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal fin1]
  have lt2 : ∀ u : ℝ≥0, u < b'.exploration.lifetime.toNNReal ↔ (u : ℝ≥0∞) < b'.exploration.lifetime := fun u => by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal fin2]
  -- jumps go to jumps, with the same sign and the same disk
  have fwd : ∀ (u : ℝ≥0) σ, IsJump (branchPath b) (u,σ) → ∃ p ∈ P, p.1 = u ∧ IsJump (branchPath b') (p.2,σ) ∧
      (0 < sideJump (branchPath b') σ p.2 ↔ 0 < sideJump (branchPath b) σ u) ∧ ∃ c c', jumpComponent b u σ = some c ∧ jumpComponent b' p.2 σ = some c' ∧
        autMap A '' (c'.chart '' Metric.ball 0 1) = c.chart '' Metric.ball 0 1 := fun u σ hj => by
    obtain ⟨n, x, hx, rfl, hσ⟩ := cut_of M e hj
    obtain ⟨n', x', hx', L⟩ := part hx
    obtain ⟨a, a1, -, a3, a4⟩ := jump_of M e hx
    obtain ⟨a', b1, b2, b3, b4⟩ := jump_of M' e' hx'
    obtain rfl := toBool_inj (a1.trans hσ)
    obtain rfl := toBool_inj (b1.trans (L.side.symm.trans hσ))
    exact ⟨_, ⟨n, x, n', x', hx, hx', L, rfl⟩, rfl, b2, by rw [← b3, ← a3, L.positive], _, _, a4, b4, L.region⟩
  have bwd : ∀ (u : ℝ≥0) σ, IsJump (branchPath b') (u,σ) → ∃ p ∈ P, p.2 = u ∧ IsJump (branchPath b) (p.1,σ) := fun u σ hj => by
    obtain ⟨n', x', hx', rfl, hσ⟩ := cut_of M' e' hj
    obtain ⟨n, x, hx, L⟩ := part' hx'
    obtain ⟨a, a1, a2, -⟩ := jump_of M e hx
    obtain rfl := toBool_inj (a1.trans (L.side.trans hσ))
    exact ⟨_, ⟨n, x, n', x', hx, hx', L, rfl⟩, rfl, a2⟩
  have dns : ∀ s t, s < t → t < b.exploration.lifetime.toNNReal → ∃ p ∈ P, p.1 ∈ Ioo s t := fun s t hst h => by
    obtain ⟨u, hu, σ, hj⟩ := R.dense s t hst ((lt1 t).1 h)
    obtain ⟨p, hp, rfl, -⟩ := fwd u σ hj
    exact ⟨p, hp, hu⟩
  obtain ⟨Θ, T1, T2⟩ := extend mono (a := b.exploration.lifetime.toNNReal) (b := b'.exploration.lifetime.toNNReal) (by
    rintro _ ⟨n, x, n', x', x1, x2, x3, rfl⟩
    obtain ⟨a, -, h1, -⟩ := jump_of M e x1
    obtain ⟨a', -, h2, -⟩ := jump_of M' e' x2
    exact ⟨(lt1 _).2 h1.2.1, (lt2 _).2 h2.2.1⟩) dns fun s t hst h => by
      obtain ⟨u, hu, σ, hj⟩ := R'.dense s t hst ((lt2 t).1 h)
      obtain ⟨p, hp, rfl, -⟩ := bwd u σ hj
      exact ⟨p, hp, hu⟩
  have T1' : ∀ u : ℝ≥0, ((Θ u : ℝ≥0) : ℝ≥0∞) < b'.exploration.lifetime ↔ (u : ℝ≥0∞) < b.exploration.lifetime := fun u => by rw [← lt1, ← lt2]; exact T1 u
  have in1 : ∀ t, ‖b'.exploration.geometry.trunk t‖ ≤ 1 := fun t => by
    exact P100.trace_le G'.sound.fin.fair G'.marks _
  have T0 : Θ 0 = 0 := by have := Θ.map_bot; rwa [bot_eq_zero] at this
  refine ⟨Θ, T1', fun u hu => ⟨in1 _, ?_⟩, fun u σ h0 hu => ?_, fun u σ hj => ?_⟩
  · let S : Set ℝ≥0 := Iio b.exploration.lifetime.toNNReal
    let Q : Set ℝ≥0 := Prod.fst '' P
    have hQ : EqOn (fun u => autMap A (b'.exploration.geometry.trunk (Θ u))) b.exploration.geometry.trunk Q := by
      rintro _ ⟨p, hp, rfl⟩
      show autMap A (b'.exploration.geometry.trunk (Θ p.1)) = _
      rw [T2 p hp]
      obtain ⟨n, x, n', x', x1, x2, x3, rfl⟩ := hp
      show autMap A (b'.exploration.geometry.trunk (qt d' g' x')) = b.exploration.geometry.trunk (qt d g x)
      rw [trunk_cut R' e' x2, trunk_cut R e x1, x3.root]
    have cont : ∀ {b : S07.CriticalBranch}, P1860.NiceRun b → ContinuousOn b.exploration.geometry.trunk (Iio b.exploration.lifetime.toNNReal) := fun {b} h => by
      refine (h.trunk.1.mono fun t ht => ⟨zero_le, le_of_lt ht⟩).congr fun t ht => ?_
      have ht' : (t : ℝ≥0∞) < b.exploration.lifetime := by
        rw [← ENNReal.coe_toNNReal h.dies.ne]; exact ENNReal.coe_lt_coe.2 ht
      exact (S07.completedTrunk_before b t ht').symm
    have c1 : ContinuousOn (fun u => autMap A (b'.exploration.geometry.trunk (Θ u))) S := by
      have c2 : ContinuousOn (fun u => b'.exploration.geometry.trunk (Θ u)) S := (cont R'.nice).comp Θ.continuous.continuousOn fun t ht => (T1 t).2 ht
      exact (P88.autMap_cont A).comp c2 fun t _ => mem_closedBall_zero_iff.2 (in1 _)
    refine hQ.of_subset_closure c1 (cont R.nice) ?_ ?_ ((lt1 u).2 hu)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨n, x, n', x', x1, x2, x3, rfl⟩ := hp
      obtain ⟨a, -, h1, -⟩ := jump_of M e x1
      exact (lt1 _).2 h1.2.1
    · intro t ht
      obtain ⟨T, t1, t2⟩ := exists_between (show t < b.exploration.lifetime.toNNReal from ht)
      refine mem_closure_iff_nhdsWithin_neBot.2 ?_
      refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff.2 fun O hO htO => ?_)
      obtain ⟨r, hr, hr2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' t1).1 (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO))
      obtain ⟨p, hp, h1, h2⟩ := dns t (min r T) (lt_min hr t1) ((min_le_right _ _).trans_lt t2)
      exact ⟨p.1, hr2 ⟨h1.le, h2.trans_le (min_le_left _ _)⟩, p, hp, rfl⟩
  · have h0' : 0 < Θ u := by rw [← T0]; exact Θ.strictMono h0
    have hz : sideJump (branchPath b') σ (Θ u) ≠ 0 → sideJump (branchPath b) σ u ≠ 0 := fun h => by
      obtain ⟨p, hp, p1, p2⟩ := bwd (Θ u) σ ⟨h0', (T1' u).2 hu, h⟩
      have : p.1 = u := Θ.injective ((T2 p hp).trans p1)
      rw [← this]; exact p2.2.2
    by_cases h : sideJump (branchPath b) σ u = 0
    · have h' : sideJump (branchPath b') σ (Θ u) = 0 := by_contra fun k => hz k h
      rw [h, h']; exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨p, hp, rfl, p2, p3, -⟩ := fwd u σ ⟨h0, hu, h⟩
      rw [T2 p hp]
      refine ⟨p3, ?_⟩
      have h1 := p2.2.2
      dsimp only at h1
      constructor
      · intro k; exact lt_of_le_of_ne (not_lt.1 fun k' => absurd (p3.2 k') k.asymm) h
      · intro k; exact lt_of_le_of_ne (not_lt.1 fun k' => absurd (p3.1 k') k.asymm) h1
  · obtain ⟨p, hp, rfl, -, -, c, c', c1, c2, c3⟩ := fwd u σ hj
    exact ⟨c, c', c1, by rw [T2 p hp]; exact c2, c3⟩

end CriticalFK.P1991
#print axioms CriticalFK.P1991.same_run
