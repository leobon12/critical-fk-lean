import CriticalFK.P2057Clock

/-! P2057, part 2: **one scalar field, two real fields: the same branch up to the clock**, when only ONE of the two branches is known to be good (`way`). This is `P1991.same_run` (P1991), whose proof is
followed here; the other branch need only have finite life and a trunk which is injective and continuous before the end: its cuts accumulate because those of the first one do, and `P2057.Rich` gives the
rest. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2057
open S05
open IGBlueprint (dWin)
open S04 (DiskAut autMap)
open S07 (branchPath sideJump IsJump jumpComponent toBool MatchedJumps cutReadout Side)
open P231 (GoodNode gm mv)
open P1991 (Ready SameRun Linked qt jump_of cut_of toBool_inj raw_root exists_cov partner partner_back extend)

/-- What the comparison uses of one branch. -/
structure Tame (d : MarkedD) (g : Geometry) : Prop where
  dies : (cutReadout 2 (d,g)).exploration.lifetime < ⊤
  cont : ContinuousOn (cutReadout 2 (d,g)).exploration.geometry.trunk {u | (u : ℝ≥0∞) < (cutReadout 2 (d,g)).exploration.lifetime}
  dense : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < (cutReadout 2 (d,g)).exploration.lifetime → ∃ u ∈ Ioo s t, ∃ σ, IsJump (branchPath (cutReadout 2 (d,g))) (u,σ)
  stops : ∀ {n x}, rawCut 2 d g n = some x → completeAt 2 d g (qt d g x) = x.time

theorem tame_ready {d : MarkedD} {g : Geometry} (h : Ready d (cutReadout 2 (d,g))) : Tame d g := by
  refine ⟨h.nice.dies, ?_, h.dense, fun hx => h.stops rfl hx⟩
  refine (h.nice.trunk.1.mono fun t ht => ⟨zero_le, ENNReal.le_toNNReal_of_coe_le (le_of_lt ht) h.nice.dies.ne⟩).congr fun t ht => ?_
  exact (S07.completedTrunk_before _ t ht).symm

theorem tame_rich {d : MarkedD} {g : Geometry} (h : Rich d g)
    (hc : ContinuousOn (cutReadout 2 (d,g)).exploration.geometry.trunk {u | (u : ℝ≥0∞) < (cutReadout 2 (d,g)).exploration.lifetime}) : Tame d g := by
  refine ⟨h.dies, hc, fun s t hst ht => ?_, fun hx => h.stops hx⟩
  obtain ⟨n, x, hx, hq⟩ := h.dense hst ht
  obtain ⟨a, -, h2, -⟩ := h.jump hx
  exact ⟨_, hq, a, h2⟩

section One
variable {d : MarkedD} {g : Geometry}

/-- **Quantum time and capacity time have the same order at the cuts.** -/
theorem order (h : Tame d g) (hM : MatchedJumps (cutReadout 2 (d,g))) {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hy : rawCut 2 d g m = some y) :
    qt d g x < qt d g y ↔ x.time < y.time := by
  have key : ∀ {n m : ℕ} {x y : PinchDisk S05.D}, rawCut 2 d g n = some x → rawCut 2 d g m = some y → x.time < y.time → qt d g x < qt d g y := fun {n m x y} hx hy hlt => by
    by_contra k
    obtain ⟨a, -, hj, -⟩ := jump_of hM rfl hx
    have hl : (qt d g x : ℝ≥0∞) < duration 2 d g := hj.2.1
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hl
    have hne : {s | (qt d g x : ℝ) < quantumClock 2 d g s}.Nonempty := ⟨s, by
      rw [← ENNReal.ofReal_coe_nnreal] at hs
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hs⟩
    have h1 : completeAt 2 d g (qt d g y) ≤ completeAt 2 d g (qt d g x) :=
      csInf_le_csInf (OrderBot.bddBelow _) hne fun s hs => lt_of_le_of_lt (NNReal.coe_le_coe.2 (not_lt.1 k)) hs
    rw [h.stops hx, h.stops hy] at h1
    exact absurd hlt (not_lt.2 h1)
  refine ⟨fun hl => ?_, key hx hy⟩
  rcases lt_trichotomy x.time y.time with k | k | k
  · exact k
  · unfold qt at hl; rw [k] at hl; exact absurd hl (lt_irrefl _)
  · exact absurd hl (key hy hx k).asymm

theorem trunk_cut (h : Tame d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    (cutReadout 2 (d,g)).exploration.geometry.trunk (qt d g x) = x.root := by
  have h1 := h.stops hx
  show parentTrace d g (completeAt 2 d g (qt d g x)) = _
  rw [h1, raw_root hx]
end One

/-- **The same branch up to the clock**, from one good branch. -/
theorem way {c : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : IGBlueprint.Fld dWin} (G : GoodNode c d J) (G' : GoodNode c d' J') (R' : Ready d' (S44.branchInField d' c J')) (hJ : J' = mv A J) (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2)
    (hd : (S44.branchInField d c J).exploration.lifetime < ⊤)
    (hc : ContinuousOn (S44.branchInField d c J).exploration.geometry.trunk {u | (u : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime})
    (hi : InjOn (S44.branchInField d c J).exploration.geometry.trunk {u | (u : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime}) :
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
  have T' : Tame d' g' := tame_ready R'
  -- the cuts of b accumulate at each cut, because those of b' do
  have more' : ∀ n x, rawCut 2 d' g' n = some x → ∀ s, x.time < s → ∃ m y, rawCut 2 d' g' m = some y ∧ x.time < y.time ∧ y.time < s := fun n x hx s hs => by
    obtain ⟨a, -, h1, -⟩ := jump_of M' rfl hx
    have h2 : completeAt 2 d' g' (qt d' g' x) < s := by rw [T'.stops hx]; exact hs
    obtain ⟨r, r1, r2⟩ := exists_lt_of_csInf_lt (reach h1.2.1) h2
    have r1' : qt d' g' x < (quantumClock 2 d' g' r).toNNReal := NNReal.coe_lt_coe.1 (r1.trans_le (Real.le_coe_toNNReal _))
    obtain ⟨t, t1, t2⟩ := exists_between r1'
    have ht : (t : ℝ≥0∞) < duration 2 d' g' := (ENNReal.coe_lt_coe.2 t2).trans_le (le_iSup (fun s => ENNReal.ofReal (quantumClock 2 d' g' s)) r)
    obtain ⟨u, hu, σ, hj⟩ := T'.dense _ _ t1 ht
    obtain ⟨m, y, hy, rfl, -⟩ := cut_of M' rfl hj
    refine ⟨m, y, hy, (order T' M' hx hy).1 hu.1, ?_⟩
    rw [← T'.stops hy]
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans_lt r2
    exact Real.lt_toNNReal_iff_coe_lt.1 (hu.2.trans t2)
  have rich : Rich d g := by
    refine ⟨M, hd, fun s hs t ht k => hi hs ht (congrArg (parentTrace d g) k), fun n x hx s hs => ?_⟩
    obtain ⟨n', x', hx', L⟩ := part hx
    have h1 : x'.time < s / (ρ ^ 2).toNNReal := by rw [lt_div_iff₀ cp, mul_comm, ← L.time]; exact hs
    obtain ⟨m', y', hy', y1, y2⟩ := more' n' x' hx' _ h1
    obtain ⟨m, y, hy, L'⟩ := part' hy'
    refine ⟨m, y, hy, ?_, ?_⟩
    · rw [L.time, L'.time]; exact mul_lt_mul_of_pos_left y1 cp
    · rw [L'.time, mul_comm]; exact (lt_div_iff₀ cp).1 y2
  have R : Tame d g := tame_rich rich hc
  let P : Set (ℝ≥0 × ℝ≥0) := {p | ∃ n x n' x', rawCut 2 d g n = some x ∧ rawCut 2 d' g' n' = some x' ∧ Linked A (ρ ^ 2).toNNReal x x' ∧ p = (qt d g x,qt d' g' x')}
  have mono : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 ↔ p.2 < q.2 := by
    rintro _ ⟨n, x, n', x', x1, x2, x3, rfl⟩ _ ⟨m, y, m', y', y1, y2, y3, rfl⟩
    show qt d g x < qt d g y ↔ qt d' g' x' < qt d' g' y'
    rw [order R M x1 y1, order T' M' x2 y2, x3.time, y3.time]
    exact mul_lt_mul_iff_right₀ cp
  have fin1 : b.exploration.lifetime ≠ ⊤ := R.dies.ne
  have fin2 : b'.exploration.lifetime ≠ ⊤ := T'.dies.ne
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
      obtain ⟨u, hu, σ, hj⟩ := T'.dense s t hst ((lt2 t).1 h)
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
      exact (congrArg (autMap A) (trunk_cut T' x2)).trans (x3.root.trans (trunk_cut R x1).symm)
    have cR : ContinuousOn b.exploration.geometry.trunk (Iio b.exploration.lifetime.toNNReal) := R.cont.mono fun t ht => (lt1 t).1 ht
    have cR' : ContinuousOn b'.exploration.geometry.trunk (Iio b'.exploration.lifetime.toNNReal) := T'.cont.mono fun t ht => (lt2 t).1 ht
    have c1 : ContinuousOn (fun u => autMap A (b'.exploration.geometry.trunk (Θ u))) S := by
      have c2 : ContinuousOn (fun u => b'.exploration.geometry.trunk (Θ u)) S := cR'.comp Θ.continuous.continuousOn fun t ht => (T1 t).2 ht
      exact (P88.autMap_cont A).comp c2 fun t _ => mem_closedBall_zero_iff.2 (in1 _)
    refine hQ.of_subset_closure c1 cR ?_ ?_ ((lt1 u).2 hu)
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

end CriticalFK.P2057
#print axioms CriticalFK.P2057.way
