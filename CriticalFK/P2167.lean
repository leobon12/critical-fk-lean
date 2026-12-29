import CriticalFK.P2126Plan
import CriticalFK.P2122Ring
import CriticalFK.P2122Inf
import CriticalFK.P2121Points
import CriticalFK.P2118Modes
import CriticalFK.P1960Defs
import CriticalFK.P1596

/-! P2167: `P2126.Gap4`, the coins of the terminals. Along the chain of the pieces the direction of the caller is the central coin (roots),
false (births at bridges) or the side of a ring (births at rings), which is the same in all charts of the code (`P2122.ring_side`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2167
open I01 P1192 P2126 P2121

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Direction of a caller of the chart. -/
def dirAt (x : PalmSample) (a : S12.Address) : Bool := ((mosaicCaller x a).map (callerDirection x.2.1)).getD false

theorem dir_eq {a : S12.Address} {d} (h : mosaicCaller x a = some d) : dirAt x a = callerDirection x.2.1 d := by
  unfold dirAt; rw [h]; rfl

/-- Both roots show the coin of the central loop. -/
theorem red_central : dirAt x [0] = centralCoin x := by
  unfold dirAt centralCoin
  cases hp : embeddedCut (markedLoop x) with
  | none => simp [mosaicCaller, hp]
  | some pair =>
    obtain ⟨h1, h2⟩ := P2118.root_loop hp
    have e1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hp]
    have e2 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
    rw [e1, e2]
    change (true && physicalDirection x.2.1 pair.2.outerFlag) = (true && physicalDirection x.2.1 pair.1.outerFlag)
    rw [P661.direction_of_loop x h1, P661.direction_of_loop x h2]

/-- A piece of the chain has a state in front of it. -/
theorem before_some (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) (hr : InU r) :
    ∃ d l, mosaicCaller x r.address = some d ∧ beforePoint c t x P m = some (d, l) := by
  have A := P865.adm_of hx.1
  have hv := A.valid t r ht
  obtain ⟨z, hz⟩ : ∃ z, mosaicState x r.address (P1752.pieceOf c x P m t r).first = some z := by
    rcases hr with hr | hr | ⟨a, u, rfl⟩
    · cases r <;> first | (cases hr; done) | exact Option.isSome_iff_exists.1 hv.2.1
    · obtain ⟨z, e, -, k2, -⟩ := P1647.jump_read ht hr hv
      exact ⟨z, k2⟩
    · obtain ⟨w, hw, -⟩ := A.alive t a u ht
      exact ⟨w, hw⟩
  obtain ⟨d, hd⟩ := P1118.caller_of_state hz
  refine ⟨d, pointed z, hd, ?_⟩
  unfold beforePoint
  rw [piece_get ht]
  simp only [Option.bind_eq_bind, Option.bind_some, P562.readMosaicPiece_request, before_eq hx ht hr, hz, hd]

theorem birth_caller {a : S12.Address} {v} (h : birthPoint a x P m = some v) : mosaicCaller x a = some v.1 := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h; exact hd

theorem after_caller {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) {v} (h : afterPoint c t x P m = some v) :
    mosaicCaller x r.address = some v.1 := by
  unfold afterPoint at h
  rw [piece_get ht] at h
  obtain ⟨_, hq, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj hq
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  rwa [P562.readMosaicPiece_request] at hd

/-- The direction of a child is false at a bridge and the side of the step at a ring. -/
theorem child_dir (hb : x.2.2.2 = false) (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) (hr : r.isJump = true) {d}
    (hd : childCaller c t x P m = some d) : ∃ e, (mosaicTrace x r.address)[(P1752.pieceOf c x P m t r).first]? = some e ∧
      callerDirection x.2.1 d = if P865.isRing r = true then decide (e.step.side = .right) else false := by
  obtain ⟨e, h1, -, h2, h3⟩ := P1960.jump_get hx ht hr
  refine ⟨e, h2, ?_⟩
  unfold childCaller at hd
  rw [piece_get ht] at hd
  obtain ⟨_, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
  cases Option.some.inj hq
  obtain ⟨b, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [P562.readMosaicPiece_request] at hc
  obtain ⟨e', he, hd⟩ := Option.bind_eq_some_iff.1 hd
  rw [h1] at he
  cases Option.some.inj he
  cases Option.some.inj hd
  by_cases hg : P865.isRing r = true
  · rw [ite_eq_left hg]
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by
      cases r <;> first | (cases hg; done) | simpa [P1923.isUp] using h3
    obtain ⟨z, hz, hev⟩ := P2118.event_at hb hc h2
    have h4 := P2118.side_dir hz hev hs
    unfold detachedCaller
    rw [hs]
    change (true && physicalDirection x.2.1 e.child.outerFlag) = decide (s = .right)
    cases h5 : physicalDirection x.2.1 e.child.outerFlag <;> rw [h5] at h4 <;> subst h4 <;> simp
  · rw [ite_eq_right hg]
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by
      cases r <;> first | (cases hr; done) | (exact absurd rfl hg) | simpa [P1923.isUp] using h3
    unfold detachedCaller
    rw [hs]
    dsimp only
    split_ifs <;> rfl

theorem terminal_coin (hx : c.Realized x P m) {t : ℕ} {a u} (ht : (P1752.reqs c)[t]? = some (.terminal a u)) :
    readCoin (terminalRead c t) x P m = dirAt x a := by
  obtain ⟨d, -, hd, -⟩ := before_some hx ht (.inr (.inr ⟨a, u, rfl⟩))
  rw [show dirAt x a = _ from dir_eq hd]
  have hs : terminalSign x (P1752.pieceOf c x P m t (.terminal a u)) = some (d.positive, callerDirection x.2.1 d) := by
    unfold terminalSign
    rw [P562.readMosaicPiece_request]
    change (mosaicCaller x a).map _ = _
    rw [show mosaicCaller x a = some d from hd]; rfl
  unfold readCoin terminalRead
  simp only [piece_get ht, Option.bind_some, hs]
  rfl

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {bound : ℕ} {s : ChartScales}

/-- **The direction of every caller along the chain is a constant or the central coin.** -/
theorem dir_fixed (hB : Surely p c bound s fun j z => (p.finite j z.1).2.2.2 = false)
    (hR : Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2) {x₀ P₀ m₀} (H : P2122.Chart c x₀ P₀ m₀)
    (hc : Chained p c bound s) : ∀ (t : ℕ) (r : MosaicRequest), (P1752.reqs c)[t]? = some r → (r.isSweep = true ∨ ∃ a u, r = .terminal a u) →
      ∃ v : Option Bool, Surely p c bound s fun j z => dirAt (p.finite j z.1) r.address = v.getD (centralCoin (p.finite j z.1)) := by
  obtain ⟨U, rank, src, hU, hl⟩ := hc
  have main : ∀ n t, rank t = n → t ∈ U → ∀ r, (P1752.reqs c)[t]? = some r → InU r → ∃ v : Option Bool,
      Surely p c bound s fun j z => dirAt (p.finite j z.1) r.address = v.getD (centralCoin (p.finite j z.1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t htn htU r hr hin
    have h := hl t htU
    cases hs : src t with
    | blue =>
      rw [hs] at h
      refine ⟨none, (hR.and h.2).mono ?_⟩
      rintro j z ⟨hx, e⟩
      obtain ⟨d, l, h1, h2⟩ := before_some hx hr hin
      exact (dir_eq h1).trans (dir_eq (birth_caller (e.symm.trans h2))).symm
    | red =>
      rw [hs] at h
      refine ⟨none, (hR.and h.2).mono ?_⟩
      rintro j z ⟨hx, e⟩
      obtain ⟨d, l, h1, h2⟩ := before_some hx hr hin
      exact ((dir_eq h1).trans (dir_eq (birth_caller (e.symm.trans h2))).symm).trans red_central
    | after t' =>
      rw [hs] at h
      obtain ⟨g1, g2, ⟨q, hq, hq'⟩, g4⟩ := h
      have hq : (P1752.reqs c)[t']? = some q := hq
      obtain ⟨v, hv⟩ := ih _ (htn ▸ g2) t' rfl g1 q hq (hq'.imp id .inl)
      refine ⟨v, ((hR.and g4).and hv).mono ?_⟩
      rintro j z ⟨⟨hx, e⟩, h3⟩
      obtain ⟨d, l, h1, h2⟩ := before_some hx hr hin
      exact ((dir_eq h1).trans (dir_eq (after_caller hq (e.symm.trans h2))).symm).trans h3
    | child t' b =>
      rw [hs] at h
      obtain ⟨-, -, ⟨⟨q, hq, hj⟩, -, hb⟩, g4⟩ := h
      have hq : (P1752.reqs c)[t']? = some q := hq
      obtain ⟨σ, hσ⟩ : ∃ σ : F14.Side, P865.isRing q = true → ∀ x P m, c.Realized x P m → ∀ e,
          (mosaicTrace x q.address)[(P1752.pieceOf c x P m t' q).first]? = some e → e.step.side = σ := by
        by_cases hg : P865.isRing q = true
        · obtain ⟨σ, hσ⟩ := P2122.ring_side H hq hg
          exact ⟨σ, fun _ => hσ⟩
        · exact ⟨.left, fun h => absurd h hg⟩
      refine ⟨some (if P865.isRing q = true then decide (σ = .right) else false), ((hR.and g4).and (hb.and hB)).mono ?_⟩
      rintro j z ⟨⟨hx, e⟩, ⟨d', h3, h4⟩, hbit⟩
      obtain ⟨d, l, h1, h2⟩ := before_some hx hr hin
      have h5 := birth_caller (e.symm.trans h2)
      cases h4.symm.trans h5
      obtain ⟨e', h6, h7⟩ := child_dir hbit hx hq hj h3
      rw [dir_eq h1, h7, Option.getD_some]
      split_ifs with hg
      · rw [hσ hg _ _ _ hx _ h6]
      · rfl
  intro t r hr hk
  refine main _ t rfl (hU t ?_) r hr (hk.imp id .inr)
  rcases hk with hk | ⟨a, u, rfl⟩
  · cases r <;> first | (cases hk; done) | exact .inl ⟨_, _, _, hr⟩
  · exact .inr ⟨_, _, hr⟩

end

/-- **`P2126.Gap4`**: the coin of every terminal is a constant or the coin of the central loop. -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2126.Gap4 := by
  intro Ω _ p F L h c hc bound
  refine ⟨{s | limitChartMeasure p c bound ≠ 0}, ?_, fun s h0 hch t a u ht => ?_⟩
  · by_cases h0 : limitChartMeasure p c bound = 0
    · rw [h0]; simp
    · exact .of_forall fun _ => h0
  obtain ⟨x₀, P₀, m₀, H⟩ := P2122.good_chart h1 h3 h.1 c bound h0
  have hR := P2122.real_sure (bound := bound) (s := s) h hc
  have hB : Surely p c bound s fun j z => (p.finite j z.1).2.2.2 = false :=
    surely_of_key h hc P2122.borel (T := fun j ω => (p.finite j ω).2.2.2 = false) (fun j => by
      obtain ⟨-, hm, hl⟩ := h.1.1.2.1 j
      exact ae_of_ae_map hm.aemeasurable (hl ▸ P1596.bit_ae (p.scale j))) fun _ _ => .of_forall fun _ _ hz _ _ => hz
  obtain ⟨v, hv⟩ := dir_fixed hB hR H hch t _ ht (.inr ⟨a, u, rfl⟩)
  exact ⟨v, (hR.and hv).mono fun j z hz => (terminal_coin hz.1 ht).trans hz.2⟩

end CriticalFK.P2167
#print axioms CriticalFK.P2167.Gap4_of
