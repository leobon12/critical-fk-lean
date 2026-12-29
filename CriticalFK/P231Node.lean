import CriticalFK.P231AllScale
import CriticalFK.S44StatementsField

/-! P231, part (4), deterministic half: one step of the tree. Two inputs of the exploration (marked disk, scalar field) which
differ by an automorphism of the disk have the same children, and the children differ by automorphisms again. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap boundaryLabel CircleLength)
open S07 (LaunchState MatchedJumps branchPath jumpEnumeration IsJump)
open P100 (Cov Fine2)

/-- The scalar field moved by an automorphism. -/
abbrev mv (A : DiskAut) (J : Fld dWin) : Fld dWin := pullAdd dWin (autMap A) (fun _ => 0) J

/-- What is used of one input: all clauses hold almost surely for a critical input, and none depends on the chart. -/
structure GoodNode (c : ℝ) (d : MarkedD) (J : Fld dWin) : Prop where
  marks : P112.Marks d
  intr : Intr d.1.1
  len : ∃ s, 0 < s ∧ CircleLength d.1.1.2.2 s
  scale : AllScale (S44.chordField c d.1.2 d.2 J)
  proper : Proper (S44.signedExploration c d.1.2 d.2 J).geometry
  sound : Sound d (S44.signedExploration c d.1.2 d.2 J).geometry
  matched : MatchedJumps (S44.branchInField d c J)
  const : ∀ j ch, (S44.branchInField d c J).exploration.offspring j = some ch →
    S44.inheritedConstant (S44.initialLaunch d c J) ch = S44.cutConst c ch

/-! ## Boundary labels -/

/-- Labels are carried to labels, from any base point. -/
theorem label_move (A : DiskAut) {ν ν' : Measure ℂ} {s s' : ℝ} (hs : 0 < s) (H : CircleLength ν s) (hs' : 0 < s') (H' : CircleLength ν' s')
    (e : ν = ν'.map (autMap A)) {x' : ℂ} (hx : ‖x'‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    autMap A (boundaryLabel ν' x' t) = boundaryLabel ν (autMap A x') t := by
  have hss : s = s' := by
    have h1 := H.2.1
    rw [e, Measure.map_apply (P88.measurable_autMap A) MeasurableSet.univ, preimage_univ, H'.2.1] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff hs'.le hs.le).1 h1).symm
  subst hss
  set y := boundaryLabel ν' x' t with hy
  have hyc : y ∈ S04.boundaryCircle := P91.label_mem ν' hx t
  have h1 : P91.cdf ν' s x' (S04.turn x' y) = t := P91.turn_label hs H' hx ⟨ht.1.le, ht.2⟩
  have hne : x' ≠ y := fun e => by
    have h0 : S04.turn x' y = 0 := by
      rw [← e]; unfold S04.turn; rw [div_self (fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx)]; simp
    rw [h0, P91.cdf_zero] at h1; exact ht.1.ne h1
  have h2 := P104.arc_mass A H'.1 hx hyc hne
  rw [← e] at h2
  have h3 : P91.cdf ν s (autMap A x') (S04.turn (autMap A x') (autMap A y)) = t := by
    unfold P91.cdf at h1 ⊢; rw [h2]; exact h1
  have h4 := P91.label_cdf_turn hs H (x := autMap A x') (P88.autMap_circle A hx) (z := autMap A y) (P88.autMap_circle A hyc)
  rw [h3] at h4
  exact h4.symm

/-! ## Two inputs which correspond -/

structure Match (A : DiskAut) (d d' : MarkedD) (J J' : Fld dWin) : Prop where
  field : unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (unitField 2 d.1.1)
  scalar : J' = mv A J
  source : autMap A d'.1.2 = d.1.2
  target : autMap A d'.2 = d.2

section
variable {c : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : Fld dWin}

/-- The geometry of an input. -/
abbrev gm (c : ℝ) (d : MarkedD) (J : Fld dWin) : Geometry := (S44.signedExploration c d.1.2 d.2 J).geometry

theorem Match.similar (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') :
    ∃ k : ℝ≥0, Cov 2 A k d d' ∧ Similar k (gm c d J) (gm c d' J') := by
  obtain ⟨ρ, hρ, k, hz⟩ := cov_of_marks h.marks h'.marks m.source m.target m.field
  refine ⟨_, k, ?_⟩
  have e := chord_dil h.marks h'.marks hρ hz c J
  have h2 := h'.scale
  rw [m.scalar, e] at h2
  have := similar_of_scale hρ h.scale h2
  unfold gm
  rw [S44.geometry_eq _ _ _ _ h.marks, S44.geometry_eq _ _ _ _ h'.marks, m.scalar, e]
  exact this

theorem Match.branch (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') {f f' : ℂ → Sph}
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f' z = f (autMap A z)) :
    S11.SameFullBranch (S44.branchInField d c J) (S44.branchInField d' c J') f f' := by
  obtain ⟨k, k1, k2⟩ := m.similar h h'
  exact same_branch_similar h.proper h'.proper h.sound h'.sound k1 k2 hf

theorem Match.path (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') :
    branchPath (S44.branchInField d c J) = branchPath (S44.branchInField d' c J') := by
  obtain ⟨k, k1, k2⟩ := m.similar h h'
  have s1 := h.sound.regap h.proper
  have s2 := h'.sound.regap h'.proper
  have r := s1.twin s2 k1 k2.scaled
  have e : branchPath (S07.cutReadout 2 (d, regap (gm c d J))) = branchPath (S07.cutReadout 2 (d', regap (gm c d' J'))) := by
    refine Prod.ext ?_ (Subtype.ext (funext fun t => ?_))
    · exact r.duration
    · exact congrArg (fun z : S05.LengthPath => z.val t) (s1.lengths_eq s2 k1 k2.scaled)
  exact (path_regap h.proper).symm.trans (e.trans (path_regap h'.proper))

/-- Two children which correspond. -/
structure ChildMatch (A : DiskAut) (ch ch' : PinchDisk S05.D) : Prop where
  time : ch.time = ch'.time
  side : ch.side = ch'.side
  positive : ch.positive = ch'.positive
  conf : MoT.Conf ch.chart dWin dWin
  conf' : MoT.Conf ch'.chart dWin dWin
  closed' : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖ch'.chart z‖ ≤ 1
  intr : Intr ch.disk.1
  intr' : Intr ch'.disk.1
  source : ‖ch'.disk.2‖ = 1
  aut : ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap θ z) = autMap A (ch'.chart z)) ∧
    unitField 2 ch'.disk.1 = MoT.chg 2 dWin (autMap θ) (unitField 2 ch.disk.1) ∧ autMap θ ch'.disk.2 = ch.disk.2

theorem raw_conf {g : Geometry} (hd : P112.Marks d) (hg : Fine2 g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    MoT.Conf x.chart dWin dWin ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖x.chart z‖ ≤ 1 := by
  obtain ⟨h1, -, rfl⟩ := P100.raw_iff.1 hx
  have cF := h1.chart hd hg.fair
  exact ⟨P100.Cht.conf cF h1.sub, fun z hz => P100.Cht.closed cF h1.sub hz⟩

theorem Match.partner (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') :
    (∀ n ch, (S44.branchInField d c J).exploration.offspring n = some ch →
      ∃ n' ch', (S44.branchInField d' c J').exploration.offspring n' = some ch' ∧ ChildMatch A ch ch') ∧
    ∀ n' ch', (S44.branchInField d' c J').exploration.offspring n' = some ch' →
      ∃ n ch, (S44.branchInField d c J).exploration.offspring n = some ch ∧ ChildMatch A ch ch' := by
  obtain ⟨k, k1, k2⟩ := m.similar h h'
  have s1 := h.sound.regap h.proper
  have s2 := h'.sound.regap h'.proper
  have r := s1.twin s2 k1 k2.scaled
  have o1 : (S44.branchInField d c J).exploration.offspring = (pinchRun 2 d (regap (gm c d J))).offspring :=
    (offspring_regap h.proper).symm
  have o2 : (S44.branchInField d' c J').exploration.offspring = (pinchRun 2 d' (regap (gm c d' J'))).offspring :=
    (offspring_regap h'.proper).symm
  have key : ∀ {n n' x x'}, rawCut 2 d (regap (gm c d J)) n = some x → rawCut 2 d' (regap (gm c d' J')) n' = some x' →
      Pair A k d d' (regap (gm c d J)) (regap (gm c d' J')) x x' →
      ChildMatch A (pinchChild 2 d (regap (gm c d J)) x) (pinchChild 2 d' (regap (gm c d' J')) x') := by
    intro n n' x x' hx hx' M
    obtain ⟨θ, t1, t2, t3⟩ := M.chart
    obtain ⟨a1, -⟩ := raw_conf h.marks s1.fin hx
    obtain ⟨a2, a3⟩ := raw_conf h'.marks s2.fin hx'
    refine ⟨?_, M.side, M.positive, a1, a2, a3, show Intr x.disk.1 from s1.cuts n x hx, show Intr x'.disk.1 from s2.cuts n' x' hx', M.prime, θ, t1, t2, t3⟩
    show (quantumClock 2 d _ x.time).toNNReal = (quantumClock 2 d' _ x'.time).toNNReal
    rw [M.time, r.clock]
  rw [o1, o2]
  constructor
  · intro n ch hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d _ n).map _ = some ch from hc)
    obtain ⟨n', x', hx', -, M⟩ := r.partner hx
    exact ⟨n', _, show (rawCut 2 d' _ n').map _ = _ by rw [hx']; rfl, key hx hx' M⟩
  · intro n' ch' hc
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d' _ n').map _ = some ch' from hc)
    obtain ⟨n, x, hx, -, M⟩ := r.back hx'
    exact ⟨n, _, show (rawCut 2 d _ n).map _ = _ by rw [hx]; rfl, key hx hx' M⟩

end

/-! ## Jump labels -/

theorem jumpChild_iff {b : S07.CriticalBranch} (hM : MatchedJumps b) {k : ℕ} {ch : PinchDisk S05.D} : S11.jumpChild b k = some ch ↔
    ∃ j n, jumpEnumeration (branchPath b) k = some j ∧ b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = S07.toBool j.2 := by
  unfold S11.jumpChild S07.cutIndex
  cases he : jumpEnumeration (branchPath b) k with
  | none => simp
  | some j =>
    by_cases hx : ∃ n ch, b.exploration.offspring n = some ch ∧ ch.time = j.1 ∧ ch.side = S07.toBool j.2
    · simp only [hx, dite_true, Option.bind_some]
      obtain ⟨ch0, h1, h2, h3⟩ := Nat.find_spec hx
      constructor
      · intro h
        rw [h1] at h; obtain rfl := Option.some.inj h
        exact ⟨j, _, rfl, h1, h2, h3⟩
      · rintro ⟨j', n, hj, a1, a2, a3⟩
        obtain rfl := Option.some.inj hj
        obtain ⟨a, b1, b2, -, -⟩ := hM.1 n ch a1
        have hja : (ch.time, a) = j := by
          refine Prod.ext a2 ?_
          rw [a3] at b1
          revert b1; cases a <;> cases j.2 <;> simp [S07.toBool]
        rw [hja] at b2
        have := (hM.2 j b2).unique ⟨ch0, h1, h2, h3⟩ ⟨ch, a1, a2, a3⟩
        rw [this]; exact a1
    · simp only [hx, dite_false, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨j', n, hj, a1, a2, a3⟩
      obtain rfl := Option.some.inj hj
      exact hx ⟨n, ch, a1, a2, a3⟩

variable {c : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : Fld dWin}

/-- **The jump with label `k` cuts off corresponding disks.** -/
theorem Match.jumpChild (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') (k : ℕ) :
    (S11.jumpChild (S44.branchInField d c J) k = none ∧ S11.jumpChild (S44.branchInField d' c J') k = none) ∨
      ∃ ch ch', S11.jumpChild (S44.branchInField d c J) k = some ch ∧ S11.jumpChild (S44.branchInField d' c J') k = some ch' ∧
        ChildMatch A ch ch' := by
  have e := m.path h h'
  obtain ⟨p1, p2⟩ := m.partner h h'
  cases h1 : S11.jumpChild (S44.branchInField d c J) k with
  | some ch =>
    obtain ⟨j, n, a1, a2, a3, a4⟩ := (jumpChild_iff h.matched).1 h1
    obtain ⟨n', ch', b1, M⟩ := p1 n ch a2
    refine Or.inr ⟨ch, ch', rfl, (jumpChild_iff h'.matched).2 ⟨j, n', e ▸ a1, b1, M.time ▸ a3, M.side ▸ a4⟩, M⟩
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hn
    obtain ⟨ch', hc⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, n', a1, a2, a3, a4⟩ := (jumpChild_iff h'.matched).1 hc
    obtain ⟨n, ch, b1, M⟩ := p2 n' ch' a2
    have := (jumpChild_iff h.matched).2 ⟨j, n, e ▸ a1, b1, M.time ▸ a3, M.side ▸ a4⟩
    rw [h1] at this; exact absurd this (by simp)

/-- **The inputs of corresponding children correspond.** -/
theorem ChildMatch.next {ch ch' : PinchDisk S05.D} (M : ChildMatch A ch ch') (hJ : J' = mv A J) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (h1 : ∃ s, 0 < s ∧ CircleLength ch.disk.1.2.2 s) (h2 : ∃ s, 0 < s ∧ CircleLength ch'.disk.1.2.2 s) :
    ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap θ z) = autMap A (ch'.chart z)) ∧
      Match θ (S07.freshMarked ch.disk u) (S07.freshMarked ch'.disk u) (pullAdd dWin ch.chart (fun _ => 0) J)
        (pullAdd dWin ch'.chart (fun _ => 0) J') := by
  obtain ⟨θ, t1, t2, t3⟩ := M.aut
  obtain ⟨s, hs, H⟩ := h1
  obtain ⟨s', hs', H'⟩ := h2
  refine ⟨θ, t1, t2, ?_, t3, ?_⟩
  · have cA := P88.conf_aut A
    have cθ := P88.conf_aut θ
    have c1 := M.conf
    have c2 := M.conf'
    rw [hJ, mv, mv,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp cA.diff cA.inj cA.maps continuousOn_const c2.diff c2.inj c2.maps continuousOn_const,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp c1.diff c1.inj c1.maps continuousOn_const cθ.diff cθ.inj cθ.maps continuousOn_const]
    simp only [add_zero]
    exact IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := dWin) (fun z hz => (t1 z (P88.mem_disk.1 hz).le).symm) _ _
  · show autMap θ (boundaryLabel ch'.disk.1.2.2 ch'.disk.2 u) = boundaryLabel ch.disk.1.2.2 ch.disk.2 u
    rw [label_move θ hs H hs' H' (M.intr.boundary M.intr' t2) M.source hu, t3]

end CriticalFK.P231
