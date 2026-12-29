import CriticalFK.P1178Final
import CriticalFK.P1179Final

/-! P534: the finite estimates of a placed pair (`P660.Gap7`, `P660.Gap8`) at ONE typical pair of fans. In the original form they hold for almost
every pair under the law of random size; the total area of such a pair is almost surely not 1. What is used are properties of (length, one fan).
The proofs are those of P1178, P1374, P1376, P1378, P1479 to P1484 with the law taken out. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S48 I01

/-- All that the finite estimates ask of a pair. -/
structure TypicalPair {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Prop where
  tame : P1374.Tame Φ q
  fine : ∀ s, P1378.Fine Φ (q.2 s)
  routed : ∀ s, P1479.Routed Φ (q.2 s)
  marks : ∀ s, P661.GoodMarks Φ (q.2 s)
  dense : ∀ s, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks (q.2 s) b (n + 1) ∈ Ioo u v

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)} {P : ℕ → ℝ} {x : ℕ → PalmSample} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

section requests
open P1178 P660
theorem requests_of (hΦ : IsFan Φ) (h0 : Φ.start = none) (hq : TypicalPair Φ q) (hseen : P660.Seen Φ P x q e H L)
    (hmesh : ExplorationMesh (P660.oneData P x H L)) : PrimaryRequests (P660.oneData P x H L) := by
  have hmodels := P1379.Gap1_of Ω Z T Φ hΦ h0 P x q e H L hseen hq.tame.typ.pair
  have hblue := blue_tendsto hseen.2.2.2.2.1
  have htraces := P1380.Gap2_of Ω Z T Φ hΦ h0 P x q e H L hseen hq.tame.typ.pair
  have hb : RingBalance (oneData P x H L) () := by
    have h : SweepMesh (oneData P x H L) () ∧ EndMesh (oneData P x H L) () ∧
        RingMesh (oneData P x H L) () ∧ RingBalance (oneData P x H L) () ∧
        SliceBalance (oneData P x H L) () := by
      simpa only [ExplorationMesh, oneData, ae_dirac_eq, eventually_pure] using hmesh
    exact h.2.2.2.1
  apply Eventually.of_forall
  intro u a i ha _
  cases u
  obtain ⟨v, τ, m, hm⟩ := hmodels a i ha
  have hn : Tendsto (fun j => finitePrimary ((oneData P x H L).finite j ())
      ((oneData P x H L).scale j) (pairAreaUnit ((oneData P x H L).scale j)) a)
      atTop (𝓝 (((oneData P x H L).limit ()).tree a)) := hseen.2.2.2.2.2.1 a
  have hmatch := fun ε (hε : 0 < ε) =>
    P1153.matched_ev hseen.2.1 hm.node hn hm.finite hb hε
  have hscale :=
    P1381.Gap3_of Unit (oneData P x H L) () a (a ++ [i]) (P1153.path v)
      (P1153.life v).toReal m τ hseen.2.1
      hm.positive_time hm.before_end hm.positive_size hm.size hm.unique hm.perimeter
      hb (htraces a i ha) hmatch
  obtain ⟨f, ε, ε', r, r', t, η, he, he', hη, ht0, ht, hev⟩ :=
    two_units (p := oneData P x H L) (ω := ()) (a := a) (b := a ++ [i])
      (Λ := (P1153.life v).toReal) (r := q.1) hseen.2.1 hseen.2.2.1 hblue hscale
  refine ⟨f, ε, ε', r, r', t, η, he, he', hη, ?_, hev⟩
  intro v' hv'
  have hv : v = v' := Sum.inr.inj (hm.node.symm.trans hv')
  subst v'
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht0 hm.finite).mpr ht

end requests

section sweeps
open S07 S08 P1153 P1374
omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem case_sweep (h0 : Φ.start = none) (hq : P1374.Tame Φ q) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) : P1179.CaseCauchy (P660.oneData P x H L) 1 := by
  intro h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i r hr hk
  cases r with
  | sweep n t u =>
    refine sweep_cauchy (base_of h0 hq.typ hS hE hR) (net_of hq hS) (P1179.one_mesh_iff.1 hE).1
      (fun a v ha u τ h1 h2 => dense_jumps h0 hq.typ hS ha h1 h2) (fun a v ha lo hi k hlo hlt => ?_) hv hr
    refine quiet h0 hq.typ hS ha ?_
    obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
    rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]
  | _ => simp [P1179.observationKind] at hk

end sweeps

section bridges
open S07 P1153 P1376
omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem case_bridge (h0 : Φ.start = none) (hq : P1376.Typical Φ q) (hS : P660.Seen Φ P x q e H L) (hM : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) : P1179.CaseCauchy (P660.oneData P x H L) 3 := by
  intro h
  refine Eventually.of_forall fun m hv i r hr hk => ?_
  cases r with
  | bridge n κ => exact bridge_cauchy (good_of h0 hq hS hM hR) hv hr
  | _ => simp [P1179.observationKind] at hk

end bridges

section central
open P660 P1179 P1378
omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem case_central (h0 : Φ.start = none) (hq : P1378.Fine Φ (q.2 false)) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) : P1179.CaseCauchy (P660.oneData P x H L) 5 := by
  intro h
  obtain ⟨-, hP, hr, -, hpl, -, -⟩ := hS
  refine Eventually.of_forall fun m hv i r hi hk => ?_
  obtain ⟨t, u, rfl⟩ : ∃ t u, r = .central t u := by cases r <;> simp [observationKind] at hk; exact ⟨_, _, rfl⟩
  have hobs : ∀ j, observationCell (oneData P x H L) h m i j =
      H j '' (centralPanel (x j)).slice ⌊(palmBlue (x j) : ℝ) * mosaicTime m t⌋₊ ⌊(palmBlue (x j) : ℝ) * mosaicTime m u⌋₊ := fun j => by
    unfold observationCell; rw [pieces_get hi]; rfl
  obtain ⟨j0, hj0⟩ := hv.exists
  have hval := hj0 _ (List.mem_of_getElem? (pieces_get hi))
  obtain ⟨-, -, -, -, -, -, -, h3, h4, h5, -⟩ := hval
  have h6 : mosaicTime m t < mosaicTime m u := by
    by_contra hn
    exact absurd h5 (not_lt.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  intro ε hε
  obtain ⟨W, hW⟩ := slice_net hr hP (P1178.blue_tendsto hpl) h3 h6 h4
    (fun u v h1 h2 h3 => pinned_dense h0 hq hpl h1 h2 h3 (show 0 < ε / 4 by positivity))
    ((one_mesh_iff.1 hE).2.2.1 (ε / 4) (by positivity)).1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hW
  refine ⟨N, fun j hj k hk => ?_⟩
  obtain ⟨a1, a2⟩ := hN j hj
  obtain ⟨b1, b2⟩ := hN k hk
  rw [hobs j, hobs k]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, h7⟩ := a1 z hz
    obtain ⟨z', hz', h8⟩ := b2 w hw
    exact ⟨z', hz', by linarith [dist_triangle_right z z' w]⟩
  · obtain ⟨w, hw, h7⟩ := b1 z hz
    obtain ⟨z', hz', h8⟩ := a2 w hw
    exact ⟨z', hz', by linarith [dist_triangle_right z' z w]⟩

end central

section terminal
open S08 P1153 P1374 P1375
omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem selection_of (h0 : Φ.start = none) (hq : P1376.Typical Φ q) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) : P1375.SelectionStable (P660.oneData P x H L) := by
  intro h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i n t hr b
  refine P1483.stable_of (base_of h0 hq hS hE hR) (P1483.full_of hq hS) (fun a v ha lo hi k hlo hlt => ?_) hv hr b
  refine quiet h0 hq hS ha ?_
  obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
  rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]

end terminal

section cover
open S07 S08 P1153 P1374 P1375
omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem cover_of (h0 : Φ.start = none) (hq : P1376.Typical Φ q) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) : P1375.TerminalCover (P660.oneData P x H L) := by
  intro h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i n t hr ε hε
  obtain ⟨m1, m2, -⟩ := P1179.one_mesh_iff.1 hE
  refine P1484.terminal_cover (base_of h0 hq hS hE hR) (fun ε hε => (hS.2.2.2.2.1 ε hε).1) m1 m2
    (fun a v ha u τ h1 h2 => dense_jumps h0 hq hS ha h1 h2) (fun a v ha => (P1484.life_facts h0 hq hS ha).1)
    (fun a v ha lo hi k hlo hlt => ?_) hv hr hε
  obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
  refine ⟨quiet h0 hq hS ha ?_, fun h3 => h2 (h3 ▸ (P1484.life_facts h0 hq hS ha).2)⟩
  rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]

end cover

theorem case_terminal (h0 : Φ.start = none) (hq : P1374.Tame Φ q) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) : P1179.CaseCauchy (P660.oneData P x H L) 2 := by
  refine P1375.terminal_cauchy_of_selection _ (fun a => ?_) (selection_of h0 hq.typ hS hE hR) (cover_of h0 hq.typ hS hE hR)
  have hN := P1374.net_of hq hS
  exact P1375.cauchy_of_limit (K := L.cell a) fun ε hε =>
    (hN.near a ε hε).and (P1375.compact_reverse (hN.cpt a) (fun w hw δ hδ =>
      (hN.dens a w hw δ hδ).mono fun j ⟨z, hz, hd⟩ => ⟨z, hz, by rwa [dist_comm]⟩) ε hε)

/-- **The observations are Cauchy at one typical pair.** -/
theorem observations_of (hΦ : IsFan Φ) (h0 : Φ.start = none) (hq : TypicalPair Φ q) (hS : P660.Seen Φ P x q e H L) (hE : ExplorationMesh (P660.oneData P x H L)) (hR : PrimaryRequests (P660.oneData P x H L)) :
    PrimaryObservationCauchy (P660.oneData P x H L) := by
  refine P1179.observationCauchy_of_cases _ (case_sweep h0 hq.tame hS hE hR) (case_terminal h0 hq.tame hS hE hR)
    (case_bridge h0 hq.tame.typ hS hE hR) ?_ (case_central h0 (hq.fine false) hS hE)
  exact P1377.caseCauchy_of_targets _ (P1479.targets_cauchy h0 hΦ.2.2.1 hq.tame.typ hq.routed hS hE hR)
    (P1480.covered h0 hS hE hq.marks hq.dense) (P1481.faces_resolved (P1376.good_of h0 hq.tame.typ hS hE hR))

end CriticalFK.P534
