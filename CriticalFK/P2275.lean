import CriticalFK.P2275Step
import CriticalFK.P2275Fork
import CriticalFK.P1897
import CriticalFK.P1991
import CriticalFK.P1991Roots
import CriticalFK.P2005
import CriticalFK.P2027Pair
import CriticalFK.P2029Sign
import CriticalFK.P2056Mate

/-! P2275, last part: **`P2028.Gap4`, the induction over the addresses.** The full set `Good`; the two root visits correspond (`roots`), callers with corresponding regions correspond (`mates`); then `first_alike`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2275
open S10 S11 P1759 P1018 P1895
open P1897 (Fit)
open IGBlueprint.Lib.N21_2Fin (CodeIx)
open P1602 (shellShift shellSphere rootView MovedCaller)
open P1552 (Full Visits Tour)
open P1899 (ExploredAlike size balls)
open P1991 (Fine Known move move_coe TwinRoots)
open P2028 (Held ball Callers)
open K13 (Met caller rootCaller)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} {V V' : Visits}

/-- **The full set.** -/
structure Good (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (c : S15.GridCode) (r : Full) : Prop where
  tour : ∃ V, Tour r V
  fine : ∀ V, Tour r V → Fine r V
  forks : ∀ n, Met r.2.1 n → Fork r.2 n
  sound : P1992.Sound (r.1.1,r.2)
  known : Known (r.1.1,r.2)
  fit : Fit ε (K13.frameOf r)
  walls : SameSystem (mapSystem (move (shellShift c) (size c) (P1897.rad_ne c)).symm (walls false r.2.1.1.1)) (walls false (P1915.pull (shellShift c) (size c) r.2.1.1.1))

/-- The central walls correspond. -/
theorem matched (hε : Scales ε) (h : Good ε c r) (h' : Good ε c r') (E : ExploredAlike c i S ρ r r') :
    P1992.Matched (move (shellShift c) (size c) (P1897.rad_ne c)).symm (r.1.1,r.2) (r'.1.1,r'.2) := by
  obtain ⟨V,hV⟩ := h.tour
  obtain ⟨V',hV'⟩ := h'.tour
  have hs := P2029.signed_eq hε h.fit h'.fit h.sound h'.sound rfl rfl (hV.1.roots true) (hV'.1.roots true) E.base
  refine ⟨?_,?_⟩
  · show SameSystem _ (walls false r'.2.1.1.1)
    rw [hs]; exact h.walls
  · have g1 : P1855.centreOf (r.1.1,r.2) = (rootView r.1).2.trace := P1551.centre_loop h.known.shown
    have g2 : P1855.centreOf (r'.1.1,r'.2) = (rootView r'.1).2.trace := P1551.centre_loop h'.known.shown
    have g3 : shellSphere c '' (rootView r'.1).2.trace = (rootView r.1).2.trace := E.base.root.2.2
    rw [Homeomorph.image_symm, move_coe, g1, g2, ← g3]
    exact (preimage_image_eq _ (P1990.aff_injective (P1897.rad_ne c))).symm

/-- **Callers with corresponding regions correspond.** -/
theorem mates (hε : Scales ε) (h : Good ε c r) (h' : Good ε c r') (E : ExploredAlike c i S ρ r r') {n n' : ℕ} (hn : Met r.2.1 n) (hn' : Met r'.2.1 n')
    (hk : (caller r'.2.1 n').kind = 0 ↔ (caller r.2.1 n).kind = 0) (hR : reg r' n' = shellSphere c ⁻¹' reg r n) :
    MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 n') := by
  have ha : size c ≠ 0 := P1897.rad_ne c
  obtain ⟨m1,-,-⟩ := P1897.match_of hε h.fit h'.fit c i ⟨E.base.root,E.base.walls⟩
  obtain ⟨l,l1,l2⟩ := m1 n hn.1
  have hl : Met r'.2.1 l := ⟨l1,fun h1 => hn.2 (l2.2.1.trans h1)⟩
  have e1 := P2027.moved_domain l2
  have e3 : (caller r'.2.1 n').node.domain = (caller r'.2.1 l).node.domain := (P1991.domain_moved h.known h'.known hn hn' hR).trans e1.symm
  have e4 : (caller r'.2.1 n').kind = (caller r'.2.1 l).kind := by
    have a3 : (caller r.2.1 n).kind = (caller r'.2.1 l).kind := l2.2.1
    have a4 := hn'.2; have a5 := hl.2
    rw [a3] at hk
    revert hk a4 a5
    generalize (caller r'.2.1 n').kind = u
    generalize (caller r'.2.1 l).kind = v
    revert u v; decide
  have : n' = l := P1896.slot_unique (d := K13.depth) (b := (K13.alone r'.2.1).1) (s := 0) h'.known.facts.fair (P1991.centred_of h'.known) hn'.1 hl.1 e3 e4
  exact this ▸ l2

/-- The rim of a root caller is the central loop. -/
theorem root_rim (h : Good ε c r) {b : Bool} {n : ℕ} (hn : K13.IsRoot r.2.1 b n) : frontier (reg r n) = P1855.centreOf (r.1.1,r.2) := by
  obtain ⟨W,t,x1,-,x3,x4,-,-⟩ := P1992.root_full h.sound.fine.seen hn (P1551.centred h.sound.fine.shown)
  have x3' : reg r n = W.side t := x3
  rw [x3', (P209.sides (P202.valid_of (h.known.seen.nice.valid false) x1) t).frontierA, x4]

/-- **The first cells**, for one pair. -/
theorem alike_of (hε : Scales ε) (hρ : 0 < ρ) (h : Good ε c r) (h' : Good ε c r') (E : ExploredAlike c i S ρ r r') (C : Callers c i S ρ r r') {m : ℕ}
    (hH : ∀ a, Encodable.encode a < m → ∀ s ∈ S, Held r.1.1 (ball c ρ s) a) : P1899.FirstAlike c i m r.1.1 r'.1.1 := by
  obtain ⟨V,hV⟩ := h.tour
  obtain ⟨V',hV'⟩ := h'.tour
  have F := h.fine V hV
  have T : TwinRoots (shellShift c) (size c) r V r' V' := P1991.twin_roots (P1897.rad_ne c) h.sound h'.sound (matched hε h h' E) hV hV'
  have B : Both c i S ρ r V r' V' := ⟨F,h'.fine V' hV',h.forks,h'.forks,C,fun n n' hn hn' => mates hε h h' E hn hn',hρ⟩
  have rim : 0 < m → ∀ s ∈ S, Disjoint (P1855.centreOf (r.1.1,r.2)) (ball c ρ s) := fun hm s hs => by
    have hn := hV.1.roots true
    have e := hV.1.blue.caller
    rw [← root_rim h hn]
    have Fk := h.forks _ hn.1
    rcases held_safe F (e ▸ Fk) (hH [] (by simpa using hm) s hs) with k | k
    · rw [hV.1.blue.part, e] at k
      exact k.symm.mono_left frontier_subset_closure
    · rw [e] at k; exact k.rim Fk
  have spot : 0 < m → shellSphere c r'.2.2 = r.2.2 := fun hm => E.spot (disjoint_left.2 fun u hu hb => by
    have g1 : P1855.centreOf (r.1.1,r.2) = (rootView r.1).2.trace := P1551.centre_loop h.known.shown
    have g3 : shellSphere c '' (rootView r'.1).2.trace = (rootView r.1).2.trace := E.base.root.2.2
    obtain ⟨v,hv,rfl⟩ := hb
    obtain ⟨s,hs,hvs⟩ := mem_iUnion₂.1 hv
    exact disjoint_left.1 (rim hm s hs) (by rw [g1, ← g3]; exact mem_image_of_mem _ hu) (mem_image_of_mem _ (mem_image_of_mem _ hvs)))
  have root : ∀ b, MovedCaller c (P598.caller r.2.1 (rootCaller r.2.1 b)) (P598.caller r'.2.1 (rootCaller r'.2.1 b)) := fun b =>
    mates hε h h' E (hV.1.roots b).1 (hV'.1.roots b).1 (iff_of_true (hV'.1.roots b).2.1 (hV.1.roots b).2.1) (T.2 b).1
  exact first_alike B hH
    (fun hm => fresh_state hV.1.blue hV'.1.blue T.1 (spot (pos_of_gt hm)) (root true) (T.2 true).1 fun s hs => by
      rw [root_rim h (hV.1.roots true)]; exact rim (pos_of_gt hm) s hs)
    (fun hm => fresh_state hV.1.red hV'.1.red T.1 (spot (pos_of_gt hm)) (root false) (T.2 false).1 fun s hs => by
      rw [root_rim h (hV.1.roots false)]; exact rim (pos_of_gt hm) s hs)

/-- **`P2028.Gap4`**, from named statements only. -/
theorem Gap4_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (hli : CriticalFK.S10.P5_7_line) (hL : CriticalFK.S10.L6_8) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3)
    (h57 : CriticalFK.S07.P5_7_repaired) (h7a : CriticalFK.S07.P5_7a) (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) (hw : CriticalFK.S44.Q17_law) (hr : CriticalFK.S44.CriticalReadout_measurable) (hf : CriticalFK.S44.Q13_fork)
    (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P2028.Gap4 := by
  intro Ω₀ _ x₀ hx q hq ht c i _ _
  have H : P1860.CutInputs := ⟨h53,h5,h57,hx3,hd,hc⟩
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have K : P2005.Inputs := ⟨H,hf,hli,h7a,hr,hw,hC,h6⟩
  have HW : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have M : P1758.MapInputs := ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,P474.critMap_exists_of h5,P460.Q13_trunk_of,hl,hd⟩
  have hF : I01.FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  obtain ⟨ε,hε,hfine⟩ := P1895.fine_ae HW M
  have a0 := ae_of_ae_map K13.frameOf_measurable.aemeasurable (P1897.fit_ae HW M hL hfine hx hq ht)
  have up := fun {p : P1832.Tour → Prop} => P1992.lower hF hx hq (p := p)
  refine ⟨{w | Good ε c w},?_,fun S ρ hO r hr r' hr' E C m hH => alike_of hε hO.1 hr hr' E C hH⟩
  filter_upwards [a0,P2036.marks_every H hF h1 h3 hx hq,up hq.shown,up (P2005.finish_ae K hΛ hq),up (P1991.good1_ae ⟨H,hf,h7a,hr,hw,hC,h6⟩ hΛ hq),
    up (P1860.nice_ae H hq),up (forks_ae K hΛ hq),up (P1992.sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx hq),up (P1864.seen_ae hC h6 hΛ hq),
    up (P1901.facts_ae hC h6 hΛ hq),up (P1853.field_ae hC h6 (P1915.pull_walls HW M (shellShift c) (P1897.rad_ne c)) hΛ hq)] with w b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  exact ⟨b2.tour,fun V hV => ⟨hV,b2,(b1 V hV).births hV,b3 w rfl V hV,P1991.contacts_of b4 hV,b5⟩,b6,b7.1.sound,⟨b8,b2,b9⟩,b0,b10⟩

end CriticalFK.P2275
#print axioms CriticalFK.P2275.Gap4_of
#check (CriticalFK.P2275.Gap4_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs →
  CriticalFK.S10.P5_7_line → CriticalFK.S10.L6_8 → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S07.P5_7a →
  CriticalFK.S44.P5_3 → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.Q17_law → CriticalFK.S44.CriticalReadout_measurable →
  CriticalFK.S44.Q13_fork → CriticalFK.S44.Q13_fresh → CriticalFK.P2028.Gap4)
