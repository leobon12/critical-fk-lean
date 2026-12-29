import CriticalFK.P2260Cross
import CriticalFK.P2178Final
import CriticalFK.P2258
import CriticalFK.P2183

/-! P2260: **`P2180.Gap7`**, the paired slot. `cross` (two charts, one direction): a single slot which a bridge has in common with a passage at x ≠ 0 is one for the partners, at the same x. The assembly uses it for both directions. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250 P2180
open P1798 (ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt Goes Spent Rises Shown trace Track Like)
open P1823 (Stop)
open P2036 (nd)
open P2148 (tt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω} {V V' : S12.Address → K13.Visit}

/-- The created interfaces of the pieces i and i' have the same length and the same rims. -/
def Alike (y : RawSurfaceData Ω) (b b' : Block Ω) (i i' : ℕ) (k : Fin 2) : Prop :=
  ∃ L, b.Reach y (i,true,(k : ℕ)) L ∧ b'.Reach y (i',true,(k : ℕ)) L ∧ ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < L → b.rim y (i,true,(k : ℕ)) φ ψ = b'.rim y (i',true,(k : ℕ)) φ ψ

/-- **One direction.** -/
theorem cross {W : Window} (C : Chart y b V) (C' : Chart y b' V') (L : P2148.Link W (tt b.r) (tt b'.r) V V') {p i i' q j j' m m' : ℕ} {a a' c c' : S12.Address} {e f e' f' : P1548.Stop}
    (hp : b.Spot p i (.sweep a e f)) (hp' : b'.Spot p i' (.sweep a' e' f')) (hq : b.Spot q j (.bridge c m)) (hq' : b'.Spot q j' (.bridge c' m')) {s s' r : ℝ≥0} (r0 : 0 < r)
    (h1 : e.At b.r.1.1 a s) (h2 : f.At b.r.1.1 a (s + r)) (h1' : e'.At b'.r.1.1 a' s') (h2' : f'.At b'.r.1.1 a' (s' + r)) {p₁ p₁' : S12.PrimaryNode} (T : Track b.r.1.1 a s b'.r.1.1 a' s' r p₁ p₁')
    (l1 : ((s + r : ℝ≥0) : ℝ≥0∞) < lifeOf p₁) (l1' : ((s' + r : ℝ≥0) : ℝ≥0∞) < lifeOf p₁') {κ : Fin 2} {τ τ' : ℝ≥0} (hb : BornAt b.r.1.1 c m κ τ) (hb' : BornAt b'.r.1.1 c' m' κ τ')
    (bd : body b.r (.bridge c m) = body b'.r (.bridge c' m')) (N : ∃ σ σ', P2148.Near W b.r.1.1 b'.r.1.1 c σ c' σ') {k l : Fin 2} (R : Alike y b b' i i' k) {x : ℝ} (hx : x ≠ 0)
    (M : Meets y.primary.scale (b.face y (i,true,(k : ℕ))) (b.face y (j,false,(l : ℕ))) x) : Meets y.primary.scale (b'.face y (i',true,(k : ℕ))) (b'.face y (j',false,(l : ℕ))) x := by
  have S := C.still
  have S' := C'.still
  have F := S.calm.ready.facts
  have F' := S'.calm.ready.facts
  have B := S.calm.fit.sam.fine.base
  have hP := B.scale
  have sw := C.sweeps _ _ _ _ _ hp _ _ _ h1 h2 T.node (lt_add_of_pos_right s r0) l1
  have sw' := C'.sweeps _ _ _ _ _ hp' _ _ _ h1' h2' T.node' (lt_add_of_pos_right s' r0) l1'
  obtain ⟨A, t₁, t₂, hr, H, hH, hsit⟩ := C.pass_at hp h1 h2
  have full := P2180.sourced_of (b := b) (fun _ => C.env.set) C.env.adm (fun p i P h => C.reads_at h) _ _ _ hp trivial k k.2
  rw [← C.input] at T hb
  rw [← C'.input] at T hb'
  cases Option.some.inj ((F.node_at a).symm.trans T.node)
  cases Option.some.inj ((F'.node_at a').symm.trans T.node')
  obtain ⟨I, v, g, x₁, n, z, D⟩ := C.landed hq hb
  obtain ⟨I', v', g', x₁', n', z', D'⟩ := C'.landed hq' hb'
  obtain rfl : z' = z := singleton_injective (D'.body.symm.trans (bd.symm.trans D.body))
  obtain ⟨rfl, d, hd, hv⟩ := (D.meets_iff hP hp trivial k l hx).1 M
  have x0 : 0 < x := lt_of_le_of_ne (ge_of_tendsto hd ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)) hx.symm
  -- the passage and its partner
  obtain ⟨_, H₁, -, hH₁, sw⟩ := sw
  obtain ⟨_, H₁', -, hH₁', sw'⟩ := sw'
  obtain ⟨E, K, Lp, sp, -, -, sh⟩ := sw k
  obtain ⟨E', K', Lp', sp', -, -, sh'⟩ := sw' k
  obtain ⟨rfl, rfl, rfl⟩ := P2178.Spent.unique (lt_add_of_pos_right s' r0) (T.spent r0 sp) sp'
  have d0 : ∀ᶠ j in atTop, 0 < d j := by
    filter_upwards [hd.eventually_const_lt x0] with j h
    exact Nat.pos_of_ne_zero fun h' => by rw [h'] at h; simp at h
  have sit : ∀ᶠ j in atTop, d j ≤ len y.primary b.ω a j (H j) k ∧ Sit (y.primary.finite j b.ω) a (H j) (P1798.sg k) (len y.primary b.ω a j (H j) k - d j) (v j) := by
    filter_upwards [hsit k, hv, d0] with j a1 a2 a3 using a1 _ _ a2 a3
  have hg : Goes y (fun j => len y.primary b.ω a j (H j) k - d j) (E - x) := by
    refine ((P2220.end_len B (F.tree.node a) (S.calm.fine a) (add_pos_of_nonneg_of_pos zero_le r0) l1 hH sp.1).sub hd).congr' ?_
    filter_upwards [sit] with j h
    rw [Nat.cast_sub h.1, sub_div]
  obtain ⟨ro, miss⟩ := joint C.tidy S hb D.neg D.kid D.gone hH l1 (sit.mono fun j h => h.2) hg
  have xLp : x ≤ Lp := by
    obtain ⟨Lf, -, f2, M, f3, f4⟩ := full
    obtain rfl := tendsto_nhds_unique f2 sh.1
    refine le_of_tendsto_of_tendsto hd f3 ?_
    filter_upwards [f4, hv, d0, hP.eventually_gt_atTop 0] with j a1 a2 a3 a4
    exact div_le_div_of_nonneg_right (by exact_mod_cast (a1 _ a3).1 ⟨_, a2⟩) a4.le
  obtain ⟨xL, i₀, c₀, e₀, c0, cx, ri, hsz⟩ := ride S (lt_add_of_pos_right s r0) l1 sp x0 xLp miss
  -- z on the two interfaces
  have hz : ∀ φ ψ, 0 ≤ φ → φ < x → x < ψ → ψ < Lp → z' ∈ b.rim y (i,true,(k : ℕ)) φ ψ := fun φ ψ _ h2 h3 _ => by
    rw [P2178.rim_part]
    refine D.see _ ?_
    filter_upwards [hv, hd.eventually_const_lt h2, hd.eventually_lt_const h3, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
    rw [lt_div_iff₀ k4] at k2
    rw [div_lt_iff₀ k4] at k3
    exact fun q hq => mem_iUnion₂.2 ⟨(v j,d j), ⟨k1, k2.le, k3.le⟩, hq⟩
  have hz' : ∀ φ ψ, 0 ≤ φ → φ < x → x < ψ → ψ < Lp → z' ∈ b'.rim y (i',true,(k : ℕ)) φ ψ := fun φ ψ h1 h2 h3 h4 => by
    obtain ⟨L₀, r1, -, r3⟩ := R
    obtain rfl := tendsto_nhds_unique r1 sh.1
    rw [← r3 φ ψ h1 (h2.trans h3) h4]; exact hz φ ψ h1 h2 h3 h4
  -- the partner of the child
  obtain ⟨i₀', ri', lk⟩ := T.rises ri
  have hpe : perimOf (nd (surfaceInput y b'.ω) (kid a' i₀')) = perimOf (nd (surfaceInput y b.ω) (kid a i₀)) := by
    obtain ⟨p', q1, q2⟩ := lk.node (F.node_at (kid a i₀))
    cases Option.some.inj ((F'.node_at _).symm.trans q1)
    exact (P2178.bare_perim q2).symm
  obtain ⟨⟨u, w, u1, u2, w1, w2, FF⟩, y0, sees'⟩ := C'.carried l1' hH₁' sp'.1 sh' c0 cx xL ri' (by rw [hpe]; exact hsz) hz'
  have hne := kid_ne a' i₀'
  have hsz' : e₀ + (x - c₀) < size (surfaceInput y b'.ω) (kid a' i₀') (roof (surfaceInput y b'.ω) a') := by unfold size; rw [ite_eq_right hne.1, hpe]; exact hsz
  obtain ⟨rfl, num⟩ := C'.same FF.side D'.side y0 hsz' D'.pos D'.lt sees' (D'.sees hP)
  -- the bridge works on the outer side of this ring
  have roofs : roof (surfaceInput y b'.ω) a' = roof (surfaceInput y b'.ω) c' := by
    rcases D'.side with ⟨h, -⟩ | ⟨-, -, -, h | ⟨a₂, i₂, h, h'⟩⟩
    · exact absurd h hne.1
    · exfalso
      obtain ⟨σ, σ', N⟩ := N
      have hc : kid a' i₀' <+: c' := h ▸ P2176.roof_prefix
      have hcore := lk.core
      rw [C.input, C'.input] at hcore
      have hc := P2148.under_near L.symm N.symm hne.1 (kid_ne a i₀).1 (congrArg (· ∩ _) hcore.symm) hc
      obtain ⟨_, _, _, b1, b2, _, _, _, b5, _⟩ := ri
      cases Option.some.inj ((F.node_at _).symm.trans b2)
      have hm : P2176.Mark (surfaceInput y b.ω) (kid a i₀) := .inr (by unfold P1823.SignAt; rw [F.tree.node (kid a i₀)]; exact b5)
      have h3 := (P2176.roof_max hm hc).length_le
      rw [← ro] at h3
      have h4 := (P2176.roof_prefix (v := surfaceInput y b.ω) (a := a)).length_le
      have h5 := (kid_ne a i₀).2.2
      omega
    · obtain ⟨rfl, -⟩ := P2148.kid_two h
      exact h'.symm
  have num := num roofs
  -- the slot of the partner stands in the passage
  refine (D'.meets_iff hP hp' trivial k l hx).2 ⟨rfl, ?_⟩
  have lb := (P2251.labels_of C'.site.fit).one _ _ FF.side
  refine pick hP (A := fun j d => (v' j,d) ∈ b'.face y (i',true,(k : ℕ)) j) fun ε hε => ?_
  have e1 : P2179.low false (e₀ - c₀) u w < x₁' := by simp only [P2179.low, Bool.false_eq_true, ite_false]; linarith
  have e2 : x₁' < P2179.high false (e₀ - c₀) u w := by simp only [P2179.high, Bool.false_eq_true, ite_false]; linarith
  filter_upwards [FF.full (ε / 2) (by linarith), lb, D'.ring, D'.num.eventually_const_lt e1, D'.num.eventually_lt_const e2, D'.num.eventually_const_lt (show x₁' - ε / 2 < x₁' by linarith), D'.num.eventually_lt_const (show x₁' < x₁' + ε / 2 by linarith),
    hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 k6 k7 k8
  rw [lt_div_iff₀ k8] at k4 k6
  rw [div_lt_iff₀ k8] at k5 k7
  obtain ⟨α, m1, m2, m3⟩ := k1 (n' j) k4.le k5.le
  rw [← roofs] at k3
  refine ⟨α.2, ?_, ?_⟩
  · rw [← k2 _ _ _ m2 k3]; exact m1
  · simp only [P2179.spot, Bool.false_eq_true, ite_false] at m3
    have m3 := abs_le.1 m3
    rw [← num] at k6 k7
    rw [abs_le]; constructor <;> nlinarith [m3.1, m3.2]

theorem Alike.symm {i i' : ℕ} {k : Fin 2} (h : Alike y b b' i i' k) : Alike y b' b i' i k := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h2, h1, fun φ ψ a1 a2 a3 => (h3 φ ψ a1 a2 a3).symm⟩

/-- **Both directions**, for partners. -/
theorem slot_iff {W : Window} (C : Chart y b V) (C' : Chart y b' V') (L : P2148.Link W (tt b.r) (tt b'.r) V V') (hin : Within W b.r b.π) (hS : List.Forall₂ (SamePart (points W) b.r b'.r) b.π b'.π)
    (R : ∀ p i i' P P', b.Spot p i P → b'.Spot p i' P' → ∀ k : Fin 2, Alike y b b' i i' k) {p i i' q j j' : ℕ} {P P' Q Q' : Part} (hp : b.Spot p i P) (hp' : b'.Spot p i' P') (hq : b.Spot q j Q) (hq' : b'.Spot q j' Q')
    (hP : IsSweep P) (hQ : Jumps Q) (k l : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    Meets y.primary.scale (b.face y (i,true,(k : ℕ))) (b.face y (j,false,(l : ℕ))) x ↔ Meets y.primary.scale (b'.face y (i',true,(k : ℕ))) (b'.face y (j',false,(l : ℕ))) x := by
  have sP := P2176.spot_same hS hp hp'
  have sQ := P2176.spot_same hS hq hq'
  have hP' : IsSweep P' := by cases P <;> cases P' <;> first | exact hP.elim | exact sP.elim | trivial
  have hQ' : Jumps Q' := by cases Q <;> cases Q' <;> first | exact hQ.elim | exact sQ.elim | trivial
  by_cases hb : ∃ c m, Q = .bridge c m
  · obtain ⟨c, m, rfl⟩ := hb
    cases Q' <;> first | exact sQ.elim | skip
    rename_i c' m'
    cases P <;> first | exact hP.elim | skip
    rename_i a e f
    cases P' <;> first | exact sP.elim | skip
    rename_i a' e' f'
    have N := P2176.near_bridge L sQ (hin _ (P2176.spot_mem hq))
    obtain ⟨⟨κ, τ, τ', b1, b2, -⟩, bd⟩ := sQ
    obtain ⟨-, -, s, t, s', h1, h2, h3, h4, h5, h6⟩ := sP
    obtain ⟨s₁, t₁, p₀, p1, p2, p3, p4, p5⟩ := C.proper _ (P2176.spot_mem hp)
    obtain rfl := P2148.at_only L.one.tree h2 p3
    have hs : P1996.span b.r.1.1 a s t ⊆ pt '' points W := by rw [← P2148.sweep_bulk L.one.tree h1 h2]; exact hin _ (P2176.spot_mem hp)
    obtain ⟨p₁, p₁', T, l1'⟩ := P2178.track_of_passage h6 h3 hs
    cases Option.some.inj (p1.symm.trans T.node)
    obtain ⟨ℓ, rfl⟩ := exists_add_of_le h3.le
    rw [add_tsub_cancel_left] at T l1' h5
    have r0 : 0 < ℓ := pos_of_lt_add_right h3
    have Rk := R _ _ _ _ _ hp hp' k
    exact ⟨cross C C' L hp hp' hq hq' r0 h1 h2 h4 h5 T p5 l1' b1 b2 bd N Rk hx,
      cross C' C L.symm hp' hp hq' hq r0 h4 h5 h1 h2 T.symm l1' p5 b2 b1 bd.symm (by obtain ⟨σ, σ', N⟩ := N; exact ⟨σ', σ, N.symm⟩) Rk.symm hx⟩
  · refine iff_of_false (fun M => hb (C.bridge_of_meets hp hq hP hQ k l hx M)) fun M => ?_
    obtain ⟨c, m, rfl⟩ := C'.bridge_of_meets hp' hq' hP' hQ' k l hx M
    cases Q <;> first | exact sQ.elim | exact hb ⟨_, _, rfl⟩

/-- What is used of a sample with marks. -/
def Rich (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) : Prop :=
  Still y ω ∧ P2262.Tidy y ω ∧ P2177.Site y ω u ∧ P2183.Fit y ω u ∧ (∀ h, eventuallyAdmissible y.primary ω h u → P1647.Env y.primary ω h u) ∧ P1644.Set3 y.primary ω u

theorem rich_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hy : IsSurface .free y) : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Rich y ω u := by
  have := P599.marks_sfinite
  obtain ⟨hp, hm⟩ := P590.extraction_of hy
  filter_upwards [P2262.tidy_ae h1 h3 hy, P2217.fine_ae h1 h3 hy, P2177.site_ae h1 h3 hy, P2183.fit_ae h1 h3 hy, P2180.envs h1 h3 hp hm, Measure.ae_ae_of_ae_prod (P1644.set3_ae h1 h3 hp hm)] with ω a1 a2 a3 a4 a5 a6
  filter_upwards [a3, a4, a5, a6] with u b3 b4 b5 b6
  exact ⟨⟨a1.calm, a2⟩, a1, b3, b4, b5, b6⟩

theorem chart_of {K : Set ℂ} {W : Window} (H : Rich y b.ω b.u) (F : P2148.Fine (tt b.r) V) (e : surfaceInput y b.ω = b.r.1.1) (ok : b.Ok y K W) : Chart y b V := by
  obtain ⟨S, T, s, G, E, M⟩ := H
  have hr : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u := by
    obtain ⟨bound, hb⟩ := ok.1.1.2.1
    exact hb.mono fun j hj => hj.2
  exact ⟨S, T, s, ⟨e, G.1, G.2.1, G.2.2.1, F, G.2.2.2.1, G.2.2.2.2.1, G.2.2.2.2.2.1, G.2.2.2.2.2.2⟩, E _ (P2176.ok_admitted ok), M, hr, ok.2.2.1, ok.2.2.2.1.proper⟩

/-- **The task.** All hypotheses are named statements. -/
theorem Gap7_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2180.Gap7 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have G := P2178.Gap3_of h1 h3 hT hC h9 h6 hs h53 h53' h57 mixed dense clock Ω y hy q hq K U W hK hKW hWU
  have R : Both y q U W fun ω r u ω' r' u' => Rich y ω u ∧ Rich y ω' u' :=
    both_of_pairs (Ψ := fun ω _ u => Rich y ω u) ⟨_, univ, rich_ae h1 h3 hy, .of_forall fun _ => trivial, fun _ h _ _ _ => h⟩
  have B : Both y q U W fun ω r _ ω' r' _ => surfaceInput y ω = r.1.1 ∧ surfaceInput y ω' = r'.1.1 ∧ ∃ V V', P2148.Fine (tt r) V ∧ P2148.Fine (tt r') V' ∧ P2148.Link W (tt r) (tt r') V V' := by
    refine ⟨univ, {r | ∃ V, P2148.Fine (tt r) V}, .of_forall fun _ => trivial, P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
    rintro ω - r ⟨V, F⟩ ω' - r' ⟨V', F'⟩ e e' hTw
    exact ⟨∅, ∅, measure_empty, measure_empty, fun u _ u' _ => ⟨e, e', V, V', F, F', P2148.link_of hWU F F' hTw⟩⟩
  refine both_mono (both_and (both_and G R) B) ?_
  rintro ω r u ω' r' u' ⟨⟨g, k1, k2⟩, e1, e2, V, V', F, F', L⟩ e e' J J' π π' ok hin ok' hS p i i' P P' s j j' Q Q' hp hp' hq hq' hP hQ k hk l hl x hx
  exact slot_iff (chart_of k1 F e1 ok) (chart_of k2 F' e2 ok') L hin hS (fun p i i' P P' a a' k => g e e' J J' π π' ok hin ok' hS p i i' P P' a a' true k k.2) hp hp' hq hq' hP hQ ⟨k, hk⟩ ⟨l, hl⟩ hx

end CriticalFK.P2260
#print axioms CriticalFK.P2260.Gap7_of
#check (CriticalFK.P2260.Gap7_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2180.Gap7)
