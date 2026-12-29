import CriticalFK.P2272Chart
import CriticalFK.P2028Plan
import CriticalFK.P2005Tour
import CriticalFK.P1900
import CriticalFK.P1862One
import CriticalFK.P1992
import CriticalFK.P2036
import CriticalFK.P2083Class
import CriticalFK.P783Loops
import CriticalFK.P1991Contacts
import CriticalFK.P2072Sub

/-! P2272, part 3: **`P2028.Gap1`**, a fixed point p of the sphere is off the tree. p is on no loop (`loops_off`: Möbius invariance), so it is not on the rim of a root; it is off the full layer of
every caller (`off_layers`), so by `Sharp` it is on the rim of no piece, and in every visit which contains it, it lies inside a later piece (`P2005.Fan.early`), which is a child (`P1552.Marks.all`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2272
open CriticalFK.I01
open P1862 (Piece marks height filling)
open S10 (childDomain fullLayer)
open K13 (Met IsExploration Data)
open P1552 (Full Tour Visits)
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-! ### Loops -/

/-- A fixed point is on no loop of the whole sphere. -/
theorem cle_off (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (p : Sph) : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ i : Occurrence Γ, p ∉ (occurrenceLoop i).trace := by
  have h0 : ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), ∀ i : Occurrence Γ, (pt 0 : Sph) ∉ (occurrenceLoop i).trace := by
    have h := P2083.zero_off hC h9
    have e : P701.sphereLoops.map Prod.snd = (ST3.cle4Law : Measure LoopCollection) := by
      have := Measure.snd_prod (μ := (ST2.Pcrit : Measure ST2.State)) (ν := (ST3.cle4Law : Measure LoopCollection))
      exact this
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    have h4 : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ᵐ Γ ∂(ST3.cle4Law : Measure LoopCollection), (s, Γ) ∉ N :=
      Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h3)
    obtain ⟨s, hs⟩ := h4.exists
    exact hs.mono fun Γ hΓ => not_not.1 fun hn => hΓ (h1 hn)
  obtain ⟨f, hf, hx⟩ : ∃ f : ST3.Sphere ≃ₜ ST3.Sphere, ST2.IsMobius f ∧ f p = pt 0 := by
    induction p using OnePoint.rec with
    | infty =>
      have hd : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
      obtain ⟨f, hf⟩ := P10.exists_frac 0 1 1 0 hd
      refine ⟨f, ⟨0, 1, 1, 0, hd, hf⟩, (hf _).trans ?_⟩
      simp [P10.frac, pt]
    | coe z =>
      have hd : (1 : ℂ) * 1 - (-z) * 0 ≠ 0 := by norm_num
      obtain ⟨f, hf⟩ := P10.exists_frac 1 (-z) 0 1 hd
      refine ⟨f, ⟨1, -z, 0, 1, hd, hf⟩, (hf _).trans ((P10.frac_pt 1 (-z) 0 1 z).trans ?_)⟩
      simp [pt]
  rw [← hC.2.2.1 f hf] at h0
  filter_upwards [ae_of_ae_map (ST3.mapCollection_continuous f).measurable.aemeasurable h0] with Γ hΓ i hi
  obtain ⟨e, he⟩ := ST3.mapCollection_spec f Γ
  apply hΓ (e i)
  rw [he, P38.loop_map_trace]
  exact ⟨p, hi, hx⟩

variable {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] {q : Kernel K13.Input Data}

omit [IsProbabilityMeasure Λ] in
/-- The loops of the input in the chart `marks`. -/
theorem loops_off (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hΛ : K13.OnSphere Λ) (p : Sph) :
    ∀ᵐ v ∂Λ, ∀ a, (P1832.loops v).multiplicity a ≠ 0 → p ∉ a.val.trace := by
  have h1 : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, p ∉ (occurrenceLoop i).trace := Measure.quasiMeasurePreserving_snd.ae (cle_off hC h9 p)
  have e : S09.sphereSamplingLaw.map (gaugeTarget .marks) = P701.sphereLoops := by rw [P701.normalized_eq, P513.normalized_law hC]; rfl
  rw [← e] at h1
  have h2 := ae_of_ae_map (P589.gaugeTarget_measurable .marks).aemeasurable h1
  have h3 := P192.marked_of_sample h2
  have h4 := ae_of_ae_map (f := fun v : K13.Input => v.2.1.1) (by fun_prop) (hΛ.ae_le h3)
  filter_upwards [h4] with v hv a ha
  exact hv ⟨(a, 0), Nat.pos_of_ne_zero ha⟩

/-! ### One tour -/

variable {w : Full} {V : Visits} {p : Sph}

/-- What is used of one sample. -/
structure Ok (r : P1832.Tour) (p : Sph) : Prop where
  shown : K13.Realizes r.1 r.2
  walls : P1862.WallFacts r
  loops : ∀ a, (P1832.loops r.1).multiplicity a ≠ 0 → p ∉ a.val.trace
  fan : ∀ n, Met r.2.1 n → P2005.Fan (marks r n) (height r n) (filling r n)
  sharp : ∀ n, Met r.2.1 n → Sharp (marks r n) (height r n) (filling r n)
  off : ∀ n, Met r.2.1 n → ∀ z ∈ IGBlueprint.D, (K13.quantum r.2.1 n).embed z = p → z ∉ (fullLayer dWin (height r n) (filling r n)).trace

/-- A point on the closed region of a root is inside. -/
theorem root_in {r : P1832.Tour} (G : Ok r p) {b : Bool} {n : ℕ} (h : K13.IsRoot r.2.1 b n) (hp : p ∈ closure (P1862.region r n)) : p ∈ P1862.region r n := by
  obtain ⟨W, h1, h2, h3, -⟩ := G.walls.side n h.1 h.2.1
  have hT := P1862.wall_two (G.walls.valid _ _ h1 h2) (S11.callerIndex n).2.1
  rw [h3] at hp ⊢
  rw [hT.closureA] at hp
  refine hp.resolve_right fun k => ?_
  obtain ⟨a, ha, e⟩ := G.walls.loop _ _ h1 h2
  exact G.loops a ha (e ▸ k)

/-- The part of the sphere which a visit has. -/
def cell (r : P1832.Tour) (W : K13.Visit) : Set Sph := (K13.quantum r.2.1 W.caller).embed '' W.part

theorem Ok.emb {r : P1832.Tour} (G : Ok r p) {n : ℕ} (hn : Met r.2.1 n) : InjOn (K13.quantum r.2.1 n).embed (Metric.closedBall 0 1) := by
  have h := (G.shown.charts n hn).2.1
  rwa [show closure IGBlueprint.D = Metric.closedBall 0 1 from closure_ball _ one_ne_zero] at h

/-- p is on the rim of no piece. -/
theorem piece_in {r : P1832.Tour} (G : Ok r p) {n : ℕ} (hn : Met r.2.1 n) {z : ℂ} (hz : z ∈ IGBlueprint.D) (hp : (K13.quantum r.2.1 n).embed z = p) {j : ℕ} {e : ℝ≥0 × S07.Side}
    {k : S05.PinchDisk S05.D} (hk : Piece (marks r n) (height r n) (filling r n) j e k) (h : p ∈ closure ((K13.quantum r.2.1 n).embed '' childDomain k)) : z ∈ childDomain k := by
  refine (G.sharp n hn z hz (G.off n hn z hz hp) j).2 e k hk ?_
  have hs := ((G.fan n hn).inside j e k hk).2.1
  rw [← hp] at h
  exact (P1991.closure_embed (K13.quantum r.2.1 n).continuous_embed (G.emb hn) hs (mem_ball_zero_iff.1 hz).le).1 h

theorem part_sub {r : P1832.Tour} (G : Ok r p) {W : K13.Visit} (hW : Met r.2.1 W.caller) (h : P2005.Begins r W) : W.part ⊆ IGBlueprint.D := by
  rcases h with ⟨-, h⟩ | ⟨j, e, k, hk, -, -, -, h⟩
  · rw [h]; exact subset_rfl
  · rw [h]; exact ((G.fan _ hW).inside j e k hk).2.1

/-- **p is on the rim of no caller of a tour.** -/
theorem region_in {r : P1832.Tour} (G : Ok r p) {V : Visits} (hT : K13.IsTour r.2 V) : ∀ a, p ∈ closure (P1862.region r (V a).caller) → p ∈ P1862.region r (V a).caller := by
  have hm := P1855.visit_met hT
  refine K13.address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [hT.blue.caller]; exact root_in G (hT.roots true)
  · rw [hT.red.caller]; exact root_in G (hT.roots false)
  · intro hp
    obtain ⟨e, k, hs⟩ := P1862.kid_step hT a i
    rcases hs.kind with ⟨hf, -⟩ | ⟨-, hc, -⟩
    · have hb : (V (K13.kid a i)).part = Metric.ball 0 1 := by
        rcases hs.begun.2 with ⟨-, -, -, h⟩ | ⟨h, -⟩
        · exact h
        · rw [hf] at h; exact absurd h (by simp)
      have e1 : P1862.region r (V (K13.kid a i)).caller = (K13.quantum r.2.1 (V a).caller).embed '' childDomain k := by
        rw [← hs.place, P1862.reg, hb]; rfl
      rw [e1] at hp ⊢
      have hsub := ((G.fan _ (hm a)).inside _ e k hs.piece).2.1
      obtain ⟨z, hz, hzp⟩ := ih (closure_mono (image_mono hsub) hp)
      exact ⟨z, piece_in G (hm a) hz hzp hs.piece hp, hzp⟩
    · rw [hc] at hp ⊢; exact ih hp

/-- p is on the rim of no visit. -/
theorem cell_in {r : P1832.Tour} (G : Ok r p) {V : Visits} (hT : K13.IsTour r.2 V) (a : S12.Address) (hp : p ∈ closure (cell r (V a))) : p ∈ cell r (V a) := by
  have hm := P1855.visit_met hT a
  have hb := P2005.begins hT a
  obtain ⟨z, hz, hzp⟩ := region_in G hT a (closure_mono (image_mono (part_sub G hm hb)) hp)
  refine ⟨z, ?_, hzp⟩
  rcases hb with ⟨-, h⟩ | ⟨j, e, k, hk, -, -, -, h⟩
  · rw [h]; exact hz
  · unfold cell at hp
    rw [h] at hp ⊢
    exact piece_in G hm hz hzp hk hp

/-- **One sample.** -/
theorem off_tree {w : Full} (G : Ok (w.1.1, w.2) p) {V : Visits} (hT : Tour w V) (hM : P1552.Marks w V) : P2028.OffTree w.1.1 p := by
  intro a
  have hm := P1855.visit_met (r := (w.1.1, w.2)) hT.1
  by_cases hp : p ∈ P598.core .marks w.1.1 a
  swap
  · exact .inl hp
  right
  have hc : P598.core .marks w.1.1 a = closure (cell (w.1.1, w.2) (V a)) := (hT.2 a).2.1
  obtain ⟨z, hz, hzp⟩ := cell_in G hT.1 a (hc ▸ hp)
  have hb := P2005.begins (r := (w.1.1, w.2)) hT.1 a
  have hzD := part_sub G (hm a) hb hz
  have F := G.fan _ (hm a)
  obtain ⟨⟨u, σ⟩, k, hk, hzk⟩ := (G.sharp _ (hm a) z hzD (G.off _ (hm a) z hzD hzp) (V a).goal).1
  have hlt : (V a).start < u := by
    rcases hb with ⟨h1, -⟩ | ⟨j, e₀, k₀, hk₀, hn, hS, h1, h2⟩
    · rw [h1]; exact hk.1.1
    · rw [h1]
      by_contra hle
      rw [h2] at hz
      exact disjoint_left.1 ((F.early _ j e₀ k₀ hk₀ hn hS).2 _ k hk (not_lt.1 hle)) hzk hz
  obtain ⟨i, hi⟩ := hM.all a u σ ⟨hk.1, hlt⟩
  refine ⟨i, ?_⟩
  rw [P1552.core_of hT hi, P2005.piece_eq (r := (w.1.1, w.2)) hk]
  obtain ⟨-, i2, i3⟩ := F.inside _ _ k hk
  exact interior_maximal subset_closure (P2072.image_open (P1864.fits_of (G.shown.charts _ (hm a))) i3 i2) ⟨z, hzk, hzp⟩

/-! ### The gap -/

theorem ok_ae (H : P2005.Inputs) (h9 : S08.P5_9) (hs : S43.U6_1a_signs) (hΛ : K13.OnSphere Λ) (hq : IsExploration q Λ) (p : Sph) : ∀ᵐ r ∂(Λ ⊗ₘ q), Ok r p := by
  have := hq.markov
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ a, (P1832.loops r.1).multiplicity a ≠ 0 → p ∉ a.val.trace := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : K13.Input => ∀ a, (P1832.loops v).multiplicity a ≠ 0 → p ∉ a.val.trace) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]; exact loops_off H.sphere h9 hΛ p
  filter_upwards [hq.shown, P1900.Gap1_of H.sphere h9 H.walls (P202.U6_1c_disk_of P201.U6_1a_new) P200.U6_1c_removal_of P201.U6_1a_new hs Λ q inferInstance hΛ hq, h1,
    P2005.fan_callers H hΛ hq, P1862.transfer P472.limit4 (sharp_ae H) Λ q inferInstance hΛ hq, off_layers hq p, P1902.Gap3_of H.sphere H.walls Λ q inferInstance hΛ hq] with r a b c d e f g
  refine ⟨a, b, c, d, fun n hn => ?_, fun n hn => ?_⟩ <;> obtain ⟨k, hk⟩ := g.2 n hn
  · exact e n hn k hk
  · exact f n hn k hk

theorem points_of (H : P2005.Inputs) (h9 : S08.P5_9) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) : CriticalFK.P2028.Gap1 := by
  intro p Ω₀ _ x₀ hx q hq
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.sphere H.walls.1)
  have := K13.surface_finite hx
  filter_upwards [P1992.lower hF hx hq (ok_ae H h9 hs (K13.surface_onSphere hx) hq p), P2036.marks_every H.cut hF h1 h3 hx hq] with w G hM
  obtain ⟨V, hV⟩ := G.shown.tour
  exact off_tree G hV (hM V hV)

/-- **`P2028.Gap1`.** -/
theorem Gap1_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (hm : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hk : CriticalFK.S44.Q17_clock) (hf : CriticalFK.S44.Q13_fork) (hl : CriticalFK.S10.P5_7_line) (ha : CriticalFK.S07.P5_7a) (q6 : CriticalFK.S44.CriticalReadout_measurable)
    (q7 : CriticalFK.S44.Q17_law) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (h9 : CriticalFK.S08.P5_9) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2028.Gap1 :=
  points_of ⟨⟨h53, h53', h57, hm, hd, hk⟩, hf, hl, ha, q6, q7, hC, h6⟩ h9 hs h1 h3

end CriticalFK.P2272
#print axioms CriticalFK.P2272.Gap1_of
#check (CriticalFK.P2272.Gap1_of : CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock →
  CriticalFK.S44.Q13_fork → CriticalFK.S10.P5_7_line → CriticalFK.S07.P5_7a → CriticalFK.S44.CriticalReadout_measurable → CriticalFK.S44.Q17_law → CriticalFK.S02.CLE4SphereLaw →
  CriticalFK.S10.P6_1 → CriticalFK.S08.P5_9 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2028.Gap1)
