import CriticalFK.P2067Plan
import CriticalFK.P2078Steps
import CriticalFK.P2066

/-! P2136: `P2067.Gap2`, limits of passages, ends, points, callers and cut-off disks. The limits are those of P2078, at every good sample (`P1860.Fit`). Here: a selected child of the tree has its step in
the finite traces (`pick_step`), a name in the tree is a name in the finite maps (`follows_of`), and a cut of the tree is a stop (`cut_stop`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2136
open S08 I01 P1153 P1374 P1823
open P2036 (nd)
open P594 (perimOf)
open P598 (rest kid BornAt nodeAt lifeOf)
open P1995 (Picks TreeName jumpOf pieceAt jumpAt callerAt)
open P2067 (JumpIs CutAt Alive Shape)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- A child is born once. -/
theorem once (S : P1860.Fit x ω) {a : S12.Address} {i : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0} (h : BornAt (surfaceInput x ω) a i k τ) (h' : BornAt (surfaceInput x ω) a i k' τ') : τ = τ' := by
  have F := P2066.facts_of S
  obtain ⟨h1, h2⟩ := F.jump_of h
  obtain ⟨-, h4⟩ := F.jump_of h'
  exact F.tree.ties a τ τ' h1 (h2.symm.trans h4)

/-- The rank of a selected child is determined. -/
theorem rank_unique (S : P1860.Fit x ω) {a : S12.Address} {f : Bool} {cut : ℝ} {r r' n : ℕ} (h : Picks (surfaceInput x ω) a f cut r n) (h' : Picks (surfaceInput x ω) a f cut r' n) : r = r' := by
  obtain ⟨τ, ⟨k, c, b, -⟩, e⟩ := h
  obtain ⟨τ', ⟨k', c', b', -⟩, e'⟩ := h'
  obtain rfl := once S b b'
  exact_mod_cast e.symm.trans e'

/-- **A child which is selected in the tree has its step in the finite traces**, selected by the same rank. `cut` separates the jumps as κ does. -/
theorem pick_step (S : P1860.Fit x ω) {a : S12.Address} {κ : ℚ} (hκ : 0 < κ) {cut : ℝ} (h00 : 0 ≤ cut)
    (hcut : ∀ τ ≤ top (nd (surfaceInput x ω) a), (κ : ℝ) < |G (path (nd (surfaceInput x ω) a)) τ| ↔ cut < |G (path (nd (surfaceInput x ω) a)) τ|)
    {f : Bool} {r n : ℕ} (hP : Picks (surfaceInput x ω) a f cut r n) {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput x ω) a n k τ) :
    ∃ I : ℕ → ℕ, At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧ (∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f)[r]? = some (I j)) ∧
      ∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧ finiteCaller (x.primary.finite j ω) a = some c ∧
        finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hv := F.tree.node a
  obtain ⟨h0, hp⟩ := F.jump_of hb
  have hτ := P2066.top_life (F.tree.top a) (F.tree.last a τ h0)
  obtain ⟨hf, hc⟩ : decide (0 < G (path (nd (surfaceInput x ω) a)) τ) = f ∧ cut < |G (path (nd (surfaceInput x ω) a)) τ| := by
    obtain ⟨τ', ⟨k', c, b1, b2, b3, b4⟩, -⟩ := hP
    obtain rfl := once S hb b1
    rw [P2066.kid_child] at b2
    cases Option.some.inj ((F.node_at _).symm.trans b2)
    exact ⟨(F.sign a n τ h0 hp).symm.trans b3, by rwa [F.perim, hp] at b4⟩
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (fun η hη => finite_big (path (nd (surfaceInput x ω) a)) (top (nd (surfaceInput x ω) a)) hη) hκ' fun τ _ => (g.free a _ hv κ hκ τ).1
  have hJ : τ ∈ J := ((hS _ le_rfl).mem τ).2 ⟨hτ, (hcut τ hτ).2 hc⟩
  have hr := F.picks_of (a := a) (n := n) h0 hp h00 hc (J := J) fun σ => by
    rw [(hS _ le_rfl).mem σ]
    exact and_congr_right fun h => hcut σ h
  rw [hf] at hr
  obtain rfl := rank_unique S hr hP
  have hA := at_of (a := a) g hε₀ hS hJ
  obtain ⟨K, hK, hk⟩ := P2078.kid_of S hb
  refine ⟨_, hA, ?_, ?_⟩
  · filter_upwards [base_ev g hv hε₀, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP
    obtain ⟨i, hi⟩ := M.find τ hτ ((hS _ le_rfl).small.trans ((hcut τ hτ).2 hc))
    have := jump_rank M (hS _ le_rfl) hP hi hJ
    rw [hf] at this ⊢
    rw [this]; rfl
  · filter_upwards [hk, hA.same g hv hK] with j h3 h4
    rw [h4]; exact h3

/-! ### Names -/

/-- The last letter of a name in the tree. -/
theorem name_last {v : SurfaceInput} {n b : S12.Address} {s : ℕ} (h : TreeName v (P873.child n s) b) : ∃ a, TreeName v n a ∧ P1995.Follows v (P2066.unit v) a [s] b := by
  match n, h with
  | [], h => exact ⟨[], rfl, h⟩
  | 0 :: t, h => exact (P2066.follows_snoc v (P2066.unit v) s b t [0]).1 h
  | (i+1) :: t, h => exact (P2066.follows_snoc v (P2066.unit v) s b (i :: t) []).1 h

/-- **A name in the tree is a name in the finite maps.** -/
theorem follows_of (S : P1860.Fit x ω) (A : S12.Address) : ∀ b, TreeName (surfaceInput x ω) A b → P873.Follows x.primary ω A b := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  induction A using P964.name_induction with
  | h0 => rintro b h; obtain rfl : b = [] := h; exact (P873.follows_root _ _).1
  | h1 => rintro b h; obtain rfl : b = [0] := h; exact (P873.follows_root _ _).2
  | h2 n s ih =>
    intro b h
    obtain ⟨a, h1, f, κ, r, m, hd, hκ, hP, hb⟩ := name_last h
    obtain rfl : b = kid a m := hb
    have hf := ih a h1
    obtain ⟨κ₂, hκ₂, hcut, hsame⟩ := P2066.blue_cut g (F.tree.node a) hκ
    rw [P2066.unit_eq F] at hP
    obtain ⟨τ, k, hτ⟩ : ∃ τ k, BornAt (surfaceInput x ω) a m k τ := by
      obtain ⟨τ, ⟨k, c, hb, -⟩, -⟩ := hP; exact ⟨τ, k, hb⟩
    obtain ⟨I, -, h3, h4⟩ := pick_step S hκ₂ (mul_pos (by exact_mod_cast hκ) g.len).le hcut hP hτ
    rw [P2066.kid_child]
    filter_upwards [hf, hsame, h3, h4] with j r1 r2 r3 ⟨e, c, q1, q2, q3⟩
    rw [P873.mosaicCaller_child, r1, q2, q3]
    have ht : requestTrace (x.primary.finite j ω) a = callerTrace (x.primary.finite j ω).2.1 c := by simp [requestTrace, q2]
    rw [← r2 f] at r3
    unfold jumpIndices at r3
    rw [ht] at r3 q1
    simp only [descendMosaicCaller, hd, Bind.bind, Option.bind_some, ite_eq_right hκ.not_ge]
    exact Option.bind_eq_some_iff.2 ⟨_, r3, Option.bind_eq_some_iff.2 ⟨_, q1, rfl⟩⟩

/-! ### Cuts -/

/-- **The step of a designated jump.** -/
theorem jump_step (S : P1860.Fit x ω) {q : MosaicRequests} {u : MosaicMarks} {i : ℕ} {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {n : ℕ} {k : Fin 2} {τ : ℝ≥0}
    (h : JumpIs (surfaceInput x ω) q u i A b n k τ) : BornAt (surfaceInput x ω) b n k τ ∧ ∃ I : ℕ → ℕ, At x.primary ω b (nd (surfaceInput x ω) b) I τ ∧
      (∀ᶠ j in atTop, designatedStep (x.primary.finite j ω) (x.primary.scale j) q u A i = some (I j)) ∧
      ∀ r f ε, q[i]? = some r → jumpOf r = some (f,ε) → ∀ᶠ j in atTop, ∃ e, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧
        mosaicJump (x.primary.finite j ω) A (x.primary.scale j) ε f (u.2[i]?.getD 0) = some (I j, e) := by
  obtain ⟨r, f, ε, h1, h2, h3, hε, hP, hb⟩ := h
  obtain ⟨I, hI, h4, h5⟩ := pick_step S hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) hP hb
  refine ⟨hb, I, hI, ?_, fun r' f' ε' h1' h3' => ?_⟩
  · filter_upwards [hf, h4] with j r1 r2
    rw [← jumps_same r1] at r2
    unfold designatedStep
    rw [h1]
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h3 <;> obtain ⟨rfl, rfl⟩ := h3 <;>
      simp only [MosaicRequest.address] at h2 <;> subst h2 <;> simpa using r2
  · cases h1.symm.trans h1'
    cases h3.symm.trans h3'
    filter_upwards [hf, h4, h5] with j r1 r2 ⟨e, c, q1, _⟩
    refine ⟨e, q1, ?_⟩
    unfold mosaicJump
    rw [jumps_same r1, trace_same r1, r2]
    simp [q1]

/-- The role of a cut: after a jump (late) or before it. -/
def role (late : Bool) : ℕ := if late then 1 else 0

/-- **A cut of the tree is a stop.** -/
theorem cut_stop (S : P1860.Fit x ω) {q : MosaicRequests} {u : MosaicMarks} {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {late : Bool} {t : MosaicTime} {s : ℝ≥0}
    (h : CutAt (surfaceInput x ω) q u A b late t s) : ∃ f : ℕ → ℕ, Stop x.primary ω b (nd (surfaceInput x ω) b) (role late) f s ∧
      ∀ᶠ j in atTop, requestStep (x.primary.finite j ω) (x.primary.scale j) q u A t = f j := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  cases t with
  | start =>
    obtain ⟨-, rfl⟩ := h
    exact ⟨fun _ => 0, ⟨by simp, fun h => absurd (G_zero _) h⟩, .of_forall fun j => rfl⟩
  | stop => exact h.elim
  | mark lo hi k =>
    obtain ⟨h1, -, h2⟩ := h
    refine ⟨fun j => ⌊F05.peelingTime (x.primary.scale j) * s⌋₊, ⟨?_, fun h0 => ?_⟩, .of_forall fun j => by rw [h1]; rfl⟩
    · exact ((tendsto_nat_floor_mul_div_atTop (R := ℝ) s.2).comp (T_atTop g.scale)).congr fun j => by simp [T, mul_comm]
    · obtain ⟨i, hi⟩ := F.tree.jump b s h0
      obtain ⟨l, hl⟩ := F.born_of h0 hi
      exact (h2 i l hl).elim
  | beforeJump i =>
    obtain ⟨rfl, n, k, h⟩ := h
    obtain ⟨-, I, hI, h1, -⟩ := jump_step S hf h
    exact ⟨I, ⟨at_tendsto g (F.tree.node b) hI, fun _ => ⟨I, hI, .of_forall fun j => rfl⟩⟩, h1.mono fun j hj => by simp only [requestStep, hj, Option.getD_some]⟩
  | afterJump i =>
    obtain ⟨rfl, n, k, h⟩ := h
    obtain ⟨-, I, hI, h1, -⟩ := jump_step S hf h
    refine ⟨fun j => I j + 1, ⟨?_, fun _ => ⟨I, hI, .of_forall fun j => rfl⟩⟩, h1.mono fun j hj => by simp only [requestStep, hj, Option.map_some, Option.getD_some]⟩
    have h1 := (at_tendsto g (F.tree.node b) hI).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h1
    exact h1.congr fun j => by rw [← add_div]; push_cast; rfl

/-- Alive in the words of the limit node. -/
theorem alive_life (S : P1860.Fit x ω) {b : S12.Address} {s : ℝ≥0} (h : Alive (surfaceInput x ω) b s) : (s : ℝ) < (life (nd (surfaceInput x ω) b)).toReal := by
  have F := P2066.facts_of S
  obtain ⟨p, h1, h2⟩ := h
  cases Option.some.inj ((F.node_at b).symm.trans h1)
  exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (F.tree.top b)).2 h2

/-- A step of the trace has a state before it. -/
theorem state_at {y : PalmSample} {a : S12.Address} {i : ℕ} {e} (h : (requestTrace y a)[i]? = some e) : ∃ z, requestState y a i = some z := by
  cases hc : finiteCaller y a with
  | none => simp [requestTrace, hc] at h
  | some c =>
    have h1 := (List.getElem?_eq_some_iff.1 h).1
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at h1
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨P873.birth _ c, by simp [requestState, hc, P873.birth]⟩
    · exact ⟨((callerTrace y.2.1 c)[i-1]).after, by simp [requestState, hc, h0.ne', List.getElem?_eq_getElem (show i - 1 < (callerTrace y.2.1 c).length by omega)]⟩

/-- Before the end of the caller the state is there. -/
theorem state_ev (S : P1860.Fit x ω) {b : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0} (hs : (s : ℝ) < (life (nd (surfaceInput x ω) b)).toReal)
    (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (s : ℝ))) : ∀ᶠ j in atTop, ∃ z, requestState (x.primary.finite j ω) b (f j) = some z := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hv := F.tree.node b
  obtain ⟨σ, ⟨h1, -⟩, h2⟩ := (P1160.node_good S.sam.fine.good hv).jumps (u := s) (τ := (life (nd (surfaceInput x ω) b)).toNNReal) (NNReal.coe_lt_coe.1 hs) le_rfl
  obtain ⟨I, n, hI, hk⟩ := jump_kid g hv (P2066.top_life (F.tree.top b) (F.tree.last b σ h2)) h2
  filter_upwards [hk, lt_ev g tendsto_id hf (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h1)] with j ⟨e, c, q1, _⟩ q2
  obtain ⟨z, hz⟩ := state_at q1
  exact P2078.state_earlier (le_of_lt q2) hz

/-! ### Pieces -/

theorem limit_congr {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j = B j) : spatialUpperLimit A = spatialUpperLimit B :=
  (P2078.upper_mono (h.mono fun _ h => h.le)).antisymm (P2078.upper_mono (h.mono fun _ h => h.ge))

/-- The piece i, by its request. -/
theorem piece_eq {h : ℕ} {u : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) : pieceAt x h (ω,u) i =
    spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell := by
  unfold pieceAt
  simp only [P1159.piece_at hr, Option.map_some, Option.getD_some]

/-- **The pieces which are no slices of rings.** -/
theorem piece_limit (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {b : S12.Address}
    (hf : P873.Follows x.primary ω r.address b) (hring : P1823.isRing r = false) {ρ T} (hS : Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b T r) : pieceAt x h (ω,u) i = T := by
  have F := P2066.facts_of S
  have hv := F.tree.node b
  rw [piece_eq hr]
  cases r with
  | fresh A =>
    obtain rfl : T = ∅ := hS
    exact P2067.upper_empty fun j => image_empty _
  | sweep A t t' =>
    obtain ⟨s, s', h1, h2, hlt, hl, rfl⟩ := hS
    change P873.Follows x.primary ω A b at hf
    obtain ⟨f, c1, c2⟩ := cut_stop S hf h1
    obtain ⟨k, d1, d2⟩ := cut_stop S hf h2
    refine (P2078.limits_of S _ b s s').1 ⟨_, f, k, s, s', hv, rfl, rfl, hlt, (alive_life S hl).le, c1, d1, ?_⟩
    filter_upwards [hf, c2, d2] with j r1 r2 r3
    rw [sweep_eq r1, ← r2, ← r3]
  | terminal A t =>
    obtain ⟨s, h1, hl, rfl⟩ := hS
    change P873.Follows x.primary ω A b at hf
    obtain ⟨f, c1, c2⟩ := cut_stop S hf h1
    have hl := alive_life S hl
    refine (P2078.limits_of S _ b s s).2 ⟨_, f, s, hv, rfl, hl, c1, ?_⟩
    filter_upwards [hf, c2, state_ev S hl c1.1] with j r1 r2 ⟨z, hz⟩
    refine ⟨z, hz, ?_⟩
    change ((mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t)).map
      (fun z : PeelState (ST1.representative (x.primary.finite j ω).2.1.1.1) => z.disk.cell)).getD ∅ = _
    rw [show requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t = f j from r2, P873.state_same r1, hz]; rfl
  | bridge A ε =>
    obtain ⟨n, k, τ, hJ, rfl⟩ := hS
    obtain ⟨hb, I, hI, -, h2⟩ := jump_step S hf hJ
    have h0 := (F.jump_of hb).1
    refine (P2078.point_limit S ⟨_, I, τ, hv, rfl, ?_, h0, hI, ?_⟩).1
    · exact (P1160.node_good S.sam.fine.good hv).last τ h0
    filter_upwards [hf, h2 _ _ _ hr rfl] with j r1 ⟨e, r2, r3⟩
    obtain ⟨z, hz⟩ := state_at r2
    refine ⟨z, hz, ?_⟩
    simp only [MosaicRequest.address] at r1 r3
    simp only [MosaicPiece.cell, readMosaicPiece, MosaicRequest.address, r3, P873.state_same r1, hz, Option.map_some, Option.getD_some]
  | face A ε | chunk A ε t t' | central t t' => simp [P1823.isRing] at hring

/-- **The disk behind a designated jump.** -/
theorem jump_limit (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {b : S12.Address}
    (hf : P873.Follows x.primary ω r.address b) {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (hJ : JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ) :
    jumpAt x h (ω,u) i = rest .marks (surfaceInput x ω) (kid b n) 0 := by
  obtain ⟨hb, I, hI, -, h2⟩ := jump_step S hf hJ
  obtain ⟨r', f, ε, h3, -, h4, -⟩ := hJ
  cases hr.symm.trans h3
  refine P2078.child_limit S hb hI ?_
  filter_upwards [h2 _ _ _ hr h4] with j ⟨e, r2, r3⟩ e' he'
  cases r2.symm.trans he'
  simp only [P1159.piece_at hr, Option.bind_some]
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h4 <;> obtain ⟨rfl, rfl⟩ := h4 <;>
    simp only [MosaicRequest.address] at r3 <;> simp [readMosaicPiece, MosaicRequest.address, r3]

/-- **`P2067.Gap2` at one good sample.** -/
theorem at_sample (S : P1860.Fit x ω) : (∀ A b, TreeName (surfaceInput x ω) A b → callerAt x ω A = rest .marks (surfaceInput x ω) b 0) ∧
    ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b →
      (P1823.isRing r = false → ∀ ρ T, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b T r → pieceAt x h (ω,u) i = T) ∧
      ∀ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ → jumpAt x h (ω,u) i = rest .marks (surfaceInput x ω) (kid b n) 0 :=
  ⟨fun A b hb => P2078.caller_limit S (follows_of S A b hb), fun _ _ _ _ hr b hb =>
    ⟨fun hring _ _ hS => piece_limit S hr (follows_of S _ b hb) hring hS, fun _ _ _ hJ => jump_limit S hr (follows_of S _ b hb) hJ⟩⟩

/-- **`P2067.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2067.Gap2 := by
  intro κ Ω _ x hx _
  filter_upwards [P2078.fit h1 h3 hx] with ω S using at_sample S

end CriticalFK.P2136
#print axioms CriticalFK.P2136.Gap2_of
