import CriticalFK.P2030Family
import CriticalFK.P2028Final
import CriticalFK.P2105Match

/-! P2030: **`RingsSupply`** from named steps (`RingsSupply_of`). The induction of P2275 gives for each of the first addresses two visits which correspond (`P2275.State`); if their callers are shared (`P2028.Shared`), the charts differ
by an automorphism of the disk which carries the lengths to the lengths, up to the unit, and the points where the rings are touched correspond: so the rings are passed with the same fractions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S10 S11 P1759 P1018 P1895 S15 I01
open IGBlueprint.Lib.N21_2Fin (CodeIx)
open P1602 (shellShift shellSphere rootView MovedCaller)
open P1552 (Full Visits Tour)
open P1899 (ExploredAlike size balls ratio Off)
open P1991 (Fine Known TwinRoots)
open P2028 (Held ball Callers PiecesIn OffTree)
open P2275 (Good Both State Like matched mates root_rim fresh_state held_safe reg)
open K13 (Met caller rootCaller)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} {V V' : Visits}

/-- **The visits of the first addresses correspond** (the setup of `P2275.alike_of`). -/
theorem states (hε : Scales ε) (hρ : 0 < ρ) (h : Good ε c r) (h' : Good ε c r') (E : ExploredAlike c i S ρ r r') (C : Callers c i S ρ r r') {m : ℕ} (hm : 0 < m)
    (hH : ∀ a, Encodable.encode a < m → ∀ s ∈ S, Held r.1.1 (ball c ρ s) a) :
    shellSphere c r'.2.2 = r.2.2 ∧ ∃ V V', Both c i S ρ r V r' V' ∧ ∀ a, Encodable.encode a < m → State c i S ρ r r' (V a) (V' a) := by
  obtain ⟨V,hV⟩ := h.tour
  obtain ⟨V',hV'⟩ := h'.tour
  have F := h.fine V hV
  have T : TwinRoots (shellShift c) (size c) r V r' V' := P1991.twin_roots (P1897.rad_ne c) h.sound h'.sound (matched hε h h' E) hV hV'
  have B : Both c i S ρ r V r' V' := ⟨F,h'.fine V' hV',h.forks,h'.forks,C,fun n n' hn hn' => mates hε h h' E hn hn',hρ⟩
  have rim : ∀ s ∈ S, Disjoint (P1855.centreOf (r.1.1,r.2)) (ball c ρ s) := fun s hs => by
    have hn := hV.1.roots true
    have e := hV.1.blue.caller
    rw [← root_rim h hn]
    have Fk := h.forks _ hn.1
    rcases held_safe F (e ▸ Fk) (hH [] (by simpa using hm) s hs) with k | k
    · rw [hV.1.blue.part, e] at k
      exact k.symm.mono_left frontier_subset_closure
    · rw [e] at k; exact k.rim Fk
  have spot : shellSphere c r'.2.2 = r.2.2 := E.spot (disjoint_left.2 fun u hu hb => by
    have g1 : P1855.centreOf (r.1.1,r.2) = (rootView r.1).2.trace := P1551.centre_loop h.known.shown
    have g3 : shellSphere c '' (rootView r'.1).2.trace = (rootView r.1).2.trace := E.base.root.2.2
    obtain ⟨v,hv,rfl⟩ := hb
    obtain ⟨s,hs,hvs⟩ := mem_iUnion₂.1 hv
    exact disjoint_left.1 (rim s hs) (by rw [g1, ← g3]; exact mem_image_of_mem _ hu) (mem_image_of_mem _ (mem_image_of_mem _ hvs)))
  have root : ∀ b, MovedCaller c (P598.caller r.2.1 (rootCaller r.2.1 b)) (P598.caller r'.2.1 (rootCaller r'.2.1 b)) := fun b =>
    mates hε h h' E (hV.1.roots b).1 (hV'.1.roots b).1 (iff_of_true (hV'.1.roots b).2.1 (hV.1.roots b).2.1) (T.2 b).1
  refine ⟨spot,V,V',B,K13.address_cases _ (fun _ => ?_) (fun _ => ?_) fun a l ih h => ?_⟩
  · exact fresh_state hV.1.blue hV'.1.blue T.1 spot (root true) (T.2 true).1 fun s hs => by rw [root_rim h (hV.1.roots true)]; exact rim s hs
  · exact fresh_state hV.1.red hV'.1.red T.1 spot (root false) (T.2 false).1 fun s hs => by rw [root_rim h (hV.1.roots false)]; exact rim s hs
  · have ha := (P1991.encode_kid a l).trans_lt h
    exact (ih ha).kid B ((ih ha).safe B (hH a ha)) l

/-- A positive node belongs to a fresh visit. -/
theorem fresh_of (T : K13.IsTour r.2 V) : ∀ a, (V a).positive = true → (V a).fresh = true := by
  refine K13.address_cases _ (fun _ => T.blue.fresh) (fun _ => T.red.fresh) fun a l _ hp => ?_
  obtain ⟨j,-,x,-,h2⟩ := T.children a l
  dsimp only at h2
  split_ifs at h2 with c1 c2
  · obtain ⟨m,-,hE⟩ := h2; exact hE.fresh
  · rw [show V (K13.kid a l) = _ from h2] at hp; cases hp
  · obtain ⟨m,-,hE⟩ := h2; rw [show (V (K13.kid a l)).positive = _ from hE.positive] at hp; cases hp

/-- **The ring of one address.** -/
theorem ring_same (B : Both c i S ρ r V r' V') {d : S12.Address} (X : State c i S ρ r r' (V d) (V' d)) (hf : (V d).fresh = true) (s : ℝ) :
    shellSphere c (P2067.ringPath r'.1.1 r'.2 V' d s) = P2067.ringPath r.1.1 r.2 V d s := by
  have F := B.fine
  have F' := B.fine'
  have m := P1991.tour_met F.tour.1 d
  have m' := P1991.tour_met F'.tour.1 d
  obtain ⟨⟨A,a1,a2⟩,-,-⟩ := (X.start B).1
  obtain ⟨t1,t2,t3⟩ := X.like.begins hf
  obtain ⟨l,hl,H⟩ := (F'.nice _ m').disk
  have turn : P2067.turned r'.1.1 d = P2067.turned r.1.1 d := by
    unfold P2067.turned
    split_ifs
    · rfl
    · obtain ⟨p,p1,p2⟩ := (F.tour.2 d).1
      obtain ⟨p',p1',p2'⟩ := (F'.tour.2 d).1
      rw [P2105.bit_of p1, P2105.bit_of p1', p2.sign, p2'.sign]
      exact congrArg (!·) X.like.up
  have fits := P1864.fits_of (F.shown.charts _ m)
  have cb : ∀ {w : ℂ}, w ∈ S04.boundaryCircle → w ∈ P223.cB := fun hw => by
    rw [show P223.cB = closure IGBlueprint.D from rfl, show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact P1863.circle_closed hw
  have hA : S04.autMap A (V' d).touch = (V d).touch := by
    rw [a1 _ (P1863.circle_closed t2)] at t3
    exact fits.2 (cb (P88.autMap_circle A t2)) (cb t1) t3
  unfold P2067.ringPath
  rw [turn, a1 _ (P1863.circle_closed (P91.label_mem _ t2 _)), ← P2067.label_move hl H A t2, hA, a2, P467.label_smul]
  · have : 0 < ratio i := by unfold ratio; positivity
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 this)).ne'
  · exact ENNReal.ofReal_ne_top

theorem rings_of (hε : Scales ε) (hρ : 0 < ρ) (h : Good ε c r) (h' : Good ε c r') (E : ExploredAlike c i S ρ r r') (C : Callers c i S ρ r r') {m : ℕ}
    (hH : ∀ a, Encodable.encode a < m + 1 → ∀ s ∈ S, Held r.1.1 (ball c ρ s) a) : SameRings c m r.1.1 r'.1.1 := by
  obtain ⟨spot,V,V',B,X⟩ := states hε hρ h h' E C (Nat.succ_pos m) hH
  have F := B.fine
  have F' := B.fine'
  refine ⟨r.2,r'.2,V,V',⟨F.shown,F.nice,F.tour.1,F.tour.2⟩,⟨F'.shown,F'.nice,F'.tour.1,F'.tour.2⟩,spot,fun d hd hp s _ => ring_same B (X d (by omega)) ?_ s⟩
  rcases hp with rfl | ⟨p,h1,h2⟩
  · exact F.tour.1.blue.fresh
  · obtain ⟨p',p1,p2⟩ := (F.tour.2 d).1
    cases Option.some.inj (h1.symm.trans p1)
    exact fresh_of F.tour.1 d ((congrArg Prod.fst p2.sign).symm.trans h2)

/-- `P2275.Good` holds almost surely (from the proof of `P2275.Gap4_of`). -/
theorem good_ae (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (hli : S10.P5_7_line) (hL : S10.L6_8) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    (h53 : S07.P5_3) (h57 : S07.P5_7_repaired) (h7a : S07.P5_7a) (h5 : S44.P5_3) (hx3 : S44.P5_3_mixed) (hd : S44.Q13_dense) (hc : S44.Q17_clock) (hw : S44.Q17_law)
    (hr : S44.CriticalReadout_measurable) (hf : S44.Q13_fork) (m2 : S44.Q13_fresh) :
    ∃ ε, Scales ε ∧ ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → ∀ q, K13.IsExploration q (I01.inputLaw x₀) → P1868.IsTidy q (I01.inputLaw x₀) → ∀ c,
      ∀ᵐ r ∂K13.jointInput x₀ q, Good ε c r := by
  have H : P1860.CutInputs := ⟨h53,h5,h57,hx3,hd,hc⟩
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have K : P2005.Inputs := ⟨H,hf,hli,h7a,hr,hw,hC,h6⟩
  have HW : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have M : P1758.MapInputs := ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,P474.critMap_exists_of h5,P460.Q13_trunk_of,hl,hd⟩
  have hF : I01.FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨ε,hε,hfine⟩ := P1895.fine_ae HW M
  refine ⟨ε,hε,fun Ω₀ _ x₀ hx q hq ht c => ?_⟩
  have := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  have a0 := ae_of_ae_map K13.frameOf_measurable.aemeasurable (P1897.fit_ae HW M hL hfine hx hq ht)
  have up := fun {p : P1832.Tour → Prop} => P1992.lower hF hx hq (p := p)
  filter_upwards [a0,P2036.marks_every H hF h1 h3 hx hq,up hq.shown,up (P2005.finish_ae K hΛ hq),up (P1991.good1_ae ⟨H,hf,h7a,hr,hw,hC,h6⟩ hΛ hq),
    up (P1860.nice_ae H hq),up (P2275.forks_ae K hΛ hq),up (P1992.sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx hq),up (P1864.seen_ae hC h6 hΛ hq),
    up (P1901.facts_ae hC h6 hΛ hq),up (P1853.field_ae hC h6 (P1915.pull_walls HW M (shellShift c) (P1897.rad_ne c)) hΛ hq)] with w b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  exact ⟨b2.tour,fun V hV => ⟨hV,b2,(b1 V hV).births hV,b3 w rfl V hV,P1991.contacts_of b4 hV,b5⟩,b6,b7.1.sound,⟨b8,b2,b9⟩,b0,b10⟩

/-- **The same rings**, from named steps. -/
theorem RingsSupply_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hL : CriticalFK.S10.L6_8) (hli : CriticalFK.S10.P5_7_line)
    (hs : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h7a : CriticalFK.S07.P5_7a) (h57 : CriticalFK.S07.P5_7_repaired)
    (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hw : CriticalFK.S44.Q17_law)
    (hJ : CriticalFK.S44.R_jumpNodes) (m2 : CriticalFK.S44.Q13_fresh) (hr : CriticalFK.S44.CriticalReadout_measurable) : RingsSupply := by
  intro Ω₀ _ x₀ hx q hq ht c i hc hl S ρ hS hρ m
  obtain ⟨𝒢,l1,l2⟩ : P2028.Pieces := P2273.Gap2_of hC h6 hJ
  have pts : P2028.Points := P2272.Gap1_of h53 h5 h57 hx3 hd hk hf hli h7a hr hw hC h6 h9 hs h1 h3
  obtain ⟨G,g1,g2⟩ := (P2274.Gap3_of hC h6 hs hL h53 h57 h5 hx3 hd hk hw hr hJ m2 : P2028.Branches) 𝒢 l1 Ω₀ x₀ hx q hq ht c i hc hl
  obtain ⟨ε,hε,hg⟩ := good_ae hT hC h9 h6 hs hli hL h1 h3 h53 h57 h7a h5 hx3 hd hk hw hr hf m2
  obtain ⟨A,hA,hA1,hA2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x₀ q) (P := fun r => PiecesIn 𝒢 r ∧ r ∈ G ∧ Good ε c r) fun _ => (l2 Ω₀ x₀ hx q hq).and (g1.and (hg Ω₀ x₀ hx q hq ht c))
  have mv : Measurable fun r : Full => r.1.1 := measurable_fst.fst
  have fin : {b : S12.Address | Encodable.encode b < m + 1}.Finite := (finite_lt_nat (m + 1)).preimage Encodable.encode_injective.injOn
  refine ⟨fun n => A ∩ ⋂ a ∈ {b : S12.Address | Encodable.encode b < m + 1}, ⋂ s ∈ S, {r : Full | Held r.1.1 (ball c (ρ n) s) a},A,fun n => ?_,?_,hA2 0,?_⟩
  · exact hA.inter (.biInter (to_countable _) fun a _ => .biInter (to_countable _) fun s _ => mv (P2028.held_measurable (P2028.ball_compact c (ρ n) s) a))
  · have h5 : ∀ᵐ r ∂K13.jointInput x₀ q, ∀ s ∈ S, OffTree r.1.1 (shellSphere c (pt s)) := (ae_ball_iff S.countable_toSet).2 fun s _ => pts _ Ω₀ x₀ hx q hq
    filter_upwards [hA2 0,h5] with r hr h5
    have h6 : ∀ᶠ n in atTop, ∀ a ∈ {b : S12.Address | Encodable.encode b < m + 1}, ∀ s ∈ S, Held r.1.1 (ball c (ρ n) s) a :=
      (eventually_all_finite fin).2 fun a _ => (eventually_all_finset S).2 fun s hs => P2028.held_small (h5 s hs) hρ a
    exact h6.mono fun n hn => ⟨hr,mem_iInter₂.2 fun a ha => mem_iInter₂.2 fun s hs => hn a ha s hs⟩
  · rintro n r ⟨hr,hb⟩ r' hr' E
    obtain ⟨a1,a2,a3⟩ := hA1 r hr
    obtain ⟨b1,b2,b3⟩ := hA1 r' hr'
    exact rings_of hε (hS n).1 a3 b3 E (g2 S (ρ n) (hS n) r a2 r' b2 E a1 b1) fun a ha s hs => mem_iInter₂.1 (mem_iInter₂.1 hb a ha) s hs

end CriticalFK.P2030
#print axioms CriticalFK.P2030.RingsSupply_of
