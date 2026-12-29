import CriticalFK.P2206Disk
import CriticalFK.P2040Plan
import CriticalFK.P2005
import CriticalFK.P2067Rim
import CriticalFK.P2042Reg
import CriticalFK.P2057
import CriticalFK.P229Fields
import CriticalFK.P1991Mate
import CriticalFK.P1992

/-! P2206: **`P2040.Gap1`** (the loops of a caller). From the loops of one fresh disk (`Loopy`) to all callers of almost every exploration (`P1862.transfer`), seen in the chart of the caller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2206
open CriticalFK.I01
open S07 P1862 P1552
open K13 (Data IsExploration)
open P598 (Inside)
open S10 (childDomain)

/-! ### One chart -/

section chart
variable {f : ℂ → Sph} (hf : Continuous f) (hi : InjOn f (Metric.closedBall 0 1)) {V : Set ℂ} (hV : V ⊆ Metric.ball 0 1)
include hf hV

theorem closure_image : closure (f '' V) = f '' closure V := by
  have hc : closure V ⊆ Metric.closedBall 0 1 := closure_minimal (hV.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hc
  exact (closure_minimal (image_mono subset_closure) (hK.image hf).isClosed).antisymm (image_closure_subset_closure_image hf)

include hi
theorem mem_closure_image {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : f z ∈ closure (f '' V) ↔ z ∈ closure V := by
  have hc : closure V ⊆ Metric.closedBall 0 1 := closure_minimal (hV.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  rw [closure_image hf hV]
  exact ⟨fun ⟨x, hx, e⟩ => hi (hc hx) hz e ▸ hx, fun h => mem_image_of_mem _ h⟩

omit hf in
theorem mem_image' {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : f z ∈ f '' V ↔ z ∈ V :=
  ⟨fun ⟨_, hx, e⟩ => hi (Metric.ball_subset_closedBall (hV hx)) hz e ▸ hx, fun h => mem_image_of_mem _ h⟩
end chart

/-- **The region of a caller inside a bounded window is its domain** seen on the sphere: the point at infinity is not in it. -/
theorem region_domain {q : S11.QuantumChart} {G : Window} (h : P223.Fits q G) (hK : IsCompact (closure (points G))) : q.embed '' IGBlueprint.D = onSphere G := by
  have ho : IsOpen (q.embed '' IGBlueprint.D) := (show P2042.Reg _ from P2067.fits_regular h).isOpen
  have hp : pole ∉ q.embed '' IGBlueprint.D := by
    intro hp
    have hc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
    have hU : IsOpen (pt '' closure (points G))ᶜ := (hK.image hc).isClosed.isOpen_compl
    have hpU : pole ∈ (pt '' closure (points G))ᶜ := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
    obtain ⟨z, h1, h2⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open (ho.inter hU) ⟨pole, hp, hpU⟩
    exact h2 (mem_image_of_mem _ (subset_closure (h.mem_iff.1 h1)))
  ext p
  constructor
  · intro h1
    induction p using OnePoint.rec with
    | infty => exact absurd h1 hp
    | coe z => exact mem_image_of_mem _ (h.mem_iff.1 h1)
  · rintro ⟨z, hz, rfl⟩; exact h.mem_iff.2 hz

/-! ### One caller -/

/-- What is used of the caller n of the tour r. -/
structure Nice (r : P1832.Tour) (n : ℕ) : Prop where
  chart : S11.ValidQuantumChart K13.depth (K13.alone r.2.1).1 0 n
  loopy : Loopy (marks r n) (P1862.height r n) (filling r n)
  fan : P2005.Fan (marks r n) (P1862.height r n) (filling r n)

namespace Nice
variable {r : P1832.Tour} {n : ℕ} (N : Nice r n)
include N

/-- The loop number i on the sphere. -/
abbrev ring (r : P1832.Tour) (n i : ℕ) : Set Sph := (K13.quantum r.2.1 n).embed '' lp (P1862.height r n) (filling r n) i
abbrev Ind (r : P1832.Tour) (n i : ℕ) : Prop := Ix (P1862.height r n) (filling r n) i

omit N in
theorem cont : Continuous (K13.quantum r.2.1 n).embed := (K13.quantum r.2.1 n).continuous_embed
theorem fits : P223.Fits (K13.quantum r.2.1 n) (K13.caller r.2.1 n).node.domain := P1864.fits_of N.chart
theorem inj : InjOn (K13.quantum r.2.1 n).embed (Metric.closedBall 0 1) := (P229.fits_emb N.fits).inj

theorem sub_ball {i : ℕ} (hi : Ind r n i) : lp (P1862.height r n) (filling r n) i ⊆ Metric.ball 0 1 := subset_closure.trans (N.loopy.loops.ins i hi)

/-- A jump has a piece. -/
theorem exists_piece {j : ℕ} {σ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life r.2 n j) (hj : jump r.2 n j σ u ≠ 0) :
    ∃ k, Piece (marks r n) (P1862.height r n) (filling r n) j (u, σ) k ∧ piece r.2 n j σ u = (K13.quantum r.2.1 n).embed '' childDomain k := by
  have h1 := (P2005.jump_iff h0 hu).1 hj
  obtain ⟨k, hk⟩ := P229.component_some (N.fan.matched j) h1
  exact ⟨k, ⟨h1, hk⟩, P2005.piece_eq (e := (u, σ)) ⟨h1, hk⟩⟩

theorem loop_ring {A : Set Sph} (hA : A ∈ P2040.loops r.2 n) : ∃ i, Ind r n i ∧ A = ring r n i := by
  obtain ⟨j, σ, u, h0, hu, hj, rfl⟩ := hA
  obtain ⟨k, hk, e⟩ := N.exists_piece h0 hu hj.ne'
  obtain ⟨i, hi, e'⟩ := N.loopy.cells j (u, σ) k hk hj
  exact ⟨i, hi, by rw [e, e']⟩

theorem ball {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) :
    (br (marks r n) (P1862.height r n) (filling r n) j).exploration.geometry.trunk u ∈ Metric.closedBall (0 : ℂ) 1 := P2005.in_ball N.fan hu

theorem sub {A : Set Sph} (hA : A ∈ P2040.loops r.2 n) : IsOpen A ∧ IsConnected A ∧ A ⊆ P2040.region r.2 n := by
  obtain ⟨i, hi, rfl⟩ := N.loop_ring hA
  have hs := N.sub_ball hi
  have hb : P2042.Reg ((K13.quantum r.2.1 n).embed '' Metric.ball 0 1) := by
    have := P2067.fits_regular N.fits
    rwa [P104.ball_eq] at this
  have ho : IsOpen (lp (P1862.height r n) (filling r n) i) := (S10.cell dWin (S10.fullLayer dWin (P1862.height r n) (filling r n)) i).isOpen
  refine ⟨?_, ⟨⟨_, mem_image_of_mem _ (P211.cell_nonempty hi)⟩, (P211.cell_preconn _ _ _).image _ cont.continuousOn⟩, ?_⟩
  · -- the open disk is open on the sphere, and what is off the loop is compact
    have e : ring r n i = (K13.quantum r.2.1 n).embed '' Metric.ball 0 1 \ (K13.quantum r.2.1 n).embed '' (Metric.closedBall 0 1 \ lp (P1862.height r n) (filling r n) i) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hs hx, rfl⟩, fun ⟨x', h1, h2⟩ => h1.2 (N.inj h1.1 (Metric.ball_subset_closedBall (hs hx)) h2 ▸ hx)⟩
      · rintro ⟨⟨x, hx, rfl⟩, h2⟩
        exact ⟨x, by by_contra k; exact h2 ⟨x, ⟨Metric.ball_subset_closedBall hx, k⟩, rfl⟩, rfl⟩
    rw [e]
    exact hb.isOpen.sdiff (((isCompact_closedBall (0 : ℂ) 1).diff ho).image cont).isClosed
  · exact image_mono hs

theorem apart {A B : Set Sph} (hA : A ∈ P2040.loops r.2 n) (hB : B ∈ P2040.loops r.2 n) (hne : A ≠ B) : Disjoint (closure A) (closure B) := by
  obtain ⟨i, hi, rfl⟩ := N.loop_ring hA
  obtain ⟨i', hi', rfl⟩ := N.loop_ring hB
  have h := N.loopy.loops.dis i i' hi hi' fun e => hne (by rw [e])
  rw [closure_image cont (N.sub_ball hi), closure_image cont (N.sub_ball hi')]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
  have h1 := Metric.ball_subset_closedBall (N.loopy.loops.ins i hi hx)
  have h2 := Metric.ball_subset_closedBall (N.loopy.loops.ins i' hi' hx')
  exact disjoint_left.1 h hx (N.inj h2 h1 e ▸ hx')

theorem off {A : Set Sph} (hA : A ∈ P2040.loops r.2 n) {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) : track r.2 n j u ∉ A := by
  obtain ⟨i, hi, rfl⟩ := N.loop_ring hA
  exact fun k => N.loopy.off i hi j u ((mem_image' N.inj (N.sub_ball hi) (N.ball hu)).1 k)

theorem touch {j : ℕ} {σ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life r.2 n j) (hj : jump r.2 n j σ u ≠ 0) :
    track r.2 n j u ∈ closure (piece r.2 n j σ u) := P2005.touches N.fan (e := (u, σ)) ((P2005.jump_iff h0 hu).1 hj)

theorem new {j : ℕ} {σ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life r.2 n j) (hj : 0 < jump r.2 n j σ u) {v : ℝ≥0} (hv : v < u) :
    track r.2 n j v ∉ closure (piece r.2 n j σ u) := by
  obtain ⟨k, hk, e⟩ := N.exists_piece h0 hu hj.ne'
  have hs := (N.fan.inside j _ k hk).2.1
  rw [e]
  exact fun h => N.loopy.fresh j _ k hk hj v hv ((mem_closure_image cont N.inj hs (N.ball ((ENNReal.coe_lt_coe.2 hv).trans hu))).1 h)

theorem first {A : Set Sph} (hA : A ∈ P2040.loops r.2 n) {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j) (hc : track r.2 n j u ∈ closure A)
    (hb : ∀ v < u, track r.2 n j v ∉ closure A) : ∃ σ, 0 < jump r.2 n j σ u ∧ piece r.2 n j σ u = A := by
  obtain ⟨i, hi, rfl⟩ := N.loop_ring hA
  obtain ⟨⟨t, σ⟩, k, hk, hp, e⟩ := N.loopy.born i hi j u ((mem_closure_image cont N.inj (N.sub_ball hi) (N.ball hu)).1 hc)
  have h1 : piece r.2 n j σ t = ring r n i := by rw [P2005.piece_eq (e := (t, σ)) hk, e]
  have h2 : track r.2 n j t ∈ closure (piece r.2 n j σ t) := P2005.touches N.fan (e := (t, σ)) hk.1
  have h3 : t = u := by
    rcases lt_trichotomy t u with h | h | h
    · exact absurd (h1 ▸ h2) (hb t h)
    · exact h
    · exact absurd (h1 ▸ hc) (N.new hk.1.1 hk.1.2.1 hp h)
  subst h3
  exact ⟨σ, hp, h1⟩

theorem few {O O' : Window} (h : Inside O O') : {A | A ∈ P2040.loops r.2 n ∧ (closure A ∩ onSphere O).Nonempty ∧ ¬closure A ⊆ onSphere O'}.Finite := by
  refine ((few_reach N.loopy.small (cont (r := r) (n := n)) (P2040.closure_on h) (P202.isOpen_onSphere O')).image (ring r n)).subset ?_
  rintro A ⟨hA, h1, h2⟩
  obtain ⟨i, hi, rfl⟩ := N.loop_ring hA
  exact ⟨i, ⟨hi, h1, h2⟩, rfl⟩

theorem reg {O : Window} (hO : IsCompact (closure (points O))) (h : S11.InternalCaller (K13.caller r.2.1 n) (points O)) :
    P2040.region r.2 n = onSphere (K13.caller r.2.1 n).node.domain :=
  region_domain N.fits (hO.of_isClosed_subset isClosed_closure (h.trans subset_closure))
end Nice

/-- **All callers of almost every exploration.** -/
theorem nice_ae (H : P2005.Inputs) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] (hΛ : K13.OnSphere Λ) {q : Kernel K13.Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, K13.Met r.2.1 n → Nice r n := by
  filter_upwards [P1902.Gap3_of H.sphere H.walls Λ q inferInstance hΛ hq, transfer P472.limit4 (loopy_ae H) Λ q inferInstance hΛ hq, P2005.fan_callers H hΛ hq, hq.shown]
    with r h1 h2 h3 h4 n hn
  obtain ⟨k, hk⟩ := h1.2 n hn
  exact ⟨h4.charts n hn, h2 n hn k hk, h3 n hn⟩

theorem facts_of {w : Full} {V : Visits} (hV : Tour w V) (h : ∀ n, K13.Met w.2.1 n → Nice (w.1.1, w.2) n) : P2040.LoopFacts w V := by
  have N : ∀ n, Visited V n → Nice (w.1.1, w.2) n := by
    rintro n ⟨b, rfl⟩
    exact h _ (P1991.tour_met hV.1 b)
  exact
    { reg := fun n hn O hO hI => (N n hn).reg hO hI
      sub := fun n hn A hA => (N n hn).sub hA
      apart := fun n hn A hA B hB hne => (N n hn).apart hA hB hne
      off := fun n hn A hA j u hu => (N n hn).off hA hu
      touch := fun n hn j σ u h0 hu hj => (N n hn).touch h0 hu hj
      none := fun n hn j σ u _ _ hj => P2057.piece_none ((N n hn).fan.matched j) fun k => k.2.2 hj
      new := fun n hn j σ u h0 hu hj v hv => (N n hn).new h0 hu hj hv
      first := fun n hn A hA j u _ hu hc hb => (N n hn).first hA hu hc hb
      few := fun n hn O O' hO => (N n hn).few hO }

/-- **Surfaces of every kind**, on every sample space. -/
theorem facts_every (H : P2005.Inputs) (hF : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input Data} (hq : IsExploration q (inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P2040.LoopFacts w V := by
  have := K13.surface_finite hx
  exact (P1992.lower hF hx hq (nice_ae H (K13.surface_onSphere hx) hq)).mono fun w hw V hV => facts_of hV hw

/-- **`P2040.Gap1`.** -/
theorem Gap1_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense)
    (clock : CriticalFK.S44.Q17_clock) (fork : CriticalFK.S44.Q13_fork) (line : CriticalFK.S10.P5_7_line) (signed : CriticalFK.S07.P5_7a) (meas : CriticalFK.S44.CriticalReadout_measurable)
    (law : CriticalFK.S44.Q17_law) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P2040.Gap1 :=
  fun _ _ _ _ _ _ hx _ hq => facts_every ⟨⟨h53, h53', h57, mixed, dense, clock⟩, fork, line, signed, meas, law, hC, h6⟩
    (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)) hx.1 hq

end CriticalFK.P2206
#print axioms CriticalFK.P2206.Gap1_of
