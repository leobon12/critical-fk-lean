import CriticalFK.P2142Rank
import CriticalFK.P2141Kids
import CriticalFK.P1771Kids
import CriticalFK.P1694Fresh

/-! P2142: every caller below an entry has a seat in the limit tree (`Seat`): it is a caller l of the tree, stopped at an end f of a window; its
children are the later children of l, and the jump of rank r of its limit path is the time at which its child number r is cut off. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153 P1159 P1163 P560 P1696 P1471
open P1294 (RankedJump)

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}

structure Seat (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j))
    (E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))) (w : S12.PrimaryNode) (l : S12.Address) (v : S12.PrimaryNode)
    (f : ℕ → ℕ) (θ : ℝ≥0) (κ : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (τ : ℕ → ℝ≥0) : Prop where
  node : t l = .inr v
  stop : P1374.End (seqData P x t H) () l v f θ
  early : (θ : ℝ) < (life v).toReal
  spot : ∀ᶠ j in atTop, ∃ d ca z, E j = some d ∧ finiteCaller (x j) l = some ca ∧
    P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z ∧
      ((d = ca ∧ f j = 0) ∨ d = P1291.stopped (x := (x j).2.1) ca z)
  kid : ∀ r, ∀ᶠ j in atTop, ∀ d, E j = some d → ∃ e, (callerChildren (x j).2.1 d)[r]? = some e ∧ finiteCaller (x j) (P873.child l (κ r)) = some e
  cut : ∀ r, Cuts x l (κ r) (I r)
  at' : ∀ r, P1374.At (seqData P x t H) () l v (I r) (τ r)
  jump : ∀ r, G (path v) (τ r) ≠ 0
  late : ∀ r, θ < τ r
  all : ∀ k, Kept x l f k → ∃ r, κ r = k
  rank : ∀ r, RankedJump (path w) (life w) r (τ r - θ)

theorem seat_of (K : Line c P x t H m) {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {w : S12.PrimaryNode} {l : S12.Address}
    {v : S12.PrimaryNode} {f : ℕ → ℕ} {θ : ℝ≥0} (hR : P1772.Route (path v) (life v)) (hv : t l = .inr v)
    (hE : P1374.End (seqData P x t H) () l v f θ) (early : (θ : ℝ) < (life v).toReal)
    (spot : ∀ᶠ j in atTop, ∃ d ca z, E j = some d ∧ finiteCaller (x j) l = some ca ∧
      P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z ∧
        ((d = ca ∧ f j = 0) ∨ d = P1291.stopped (x := (x j).2.1) ca z))
    (kid : ∀ r, ∀ᶠ j in atTop, ∀ d, E j = some d → ∃ e, (callerChildren (x j).2.1 d)[r]? = some e ∧
      finiteCaller (x j) (P873.child l (Nat.nth (Kept x l f) r)) = some e)
    (hpath : ∀ u, path w u = path v (θ + u)) (hlife : life w = ENNReal.ofReal ((life v).toReal - θ))
    (hlate : ∀ k, Kept x l f k → ∀ τ, G (path v) τ ≠ 0 → P594.perimOf (t (P873.child l k)) = |G (path v) τ| → θ < τ) :
    ∃ κ I τ, Seat P x t H E w l v f θ κ I τ := by
  have g := K.good.base
  have hF := K.good.full
  have G0 := K.good.jumps hv
  choose I τ h1 h2 h3 using P1483.kid_step g hF hv
  have h3 : ∀ k, Cuts x l k (I k) := h3
  have hs : ∀ k, P594.perimOf (t (P873.child l k)) = |G (path v) (τ k)| := fun k => cuts_size g K.good.fine hv (h2 k) (h3 k)
  have hinf := kept_infinite K.good hv hE early
  have late : ∀ r, θ < τ (Nat.nth (Kept x l f) r) := fun r => hlate _ (Nat.nth_mem_of_infinite hinf r) _ (h1 _) (hs _)
  have all : ∀ k, Kept x l f k → ∃ r, Nat.nth (Kept x l f) r = k := fun k hk => ⟨Nat.count (Kept x l f) k, Nat.nth_count hk⟩
  refine ⟨Nat.nth (Kept x l f), fun r => I (Nat.nth (Kept x l f) r), fun r => τ (Nat.nth (Kept x l f) r), hv, hE, early, spot, kid,
    fun r => h3 _, fun r => h2 _, fun r => h1 _, late, all, ?_⟩
  refine ranked_of hR hpath (fun s h => ?_) late (fun r => h1 _) (fun s hs' h0 => ?_) fun r r' h => ?_
  · have h4 := G0.last _ h
    rw [hlife, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg s.coe_nonneg).2 ?_
    change ((θ + s : ℝ≥0) : ℝ) < (life v).toReal at h4
    push_cast at h4; linarith
  · obtain ⟨I', k, hA, hI⟩ := P1374.jump_kid g hv (P1694.top_of (G0.last s h0)) h0
    have h4 := cuts_size g K.good.fine hv hA hI
    have h5 : τ k = s := K.good.fine.good.ties l v hv _ _ (h1 k) ((hs k).symm.trans h4)
    have hk : Kept x l f k := by
      by_contra h
      exact absurd (kept_time K.good hv hE h0 h4 h) (not_le.2 hs')
    obtain ⟨r, hr⟩ := all k hk
    exact ⟨r, by rw [hr, h5]⟩
  · have := perims_anti g hF K.good.fine l (Nat.nth_strictMono hinf h)
    dsimp only at this ⊢
    rwa [← hs, ← hs]

/-- The shape of a node does not depend on its number: limit of a caller which is a caller of the tree. -/
theorem same_node {C : ChartCut c} (r : Run c P x (fun _ => m) t C) {b : Option (Fin c.blocks)} {i : ℕ} {a l : S12.Address} {v w : S12.PrimaryNode}
    (hv : t l = .inr v) (hw : C.2.2 b i a = .inr w)
    (h : ∀ᶠ j in atTop, ((cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a) = finiteCaller (x j) l) :
    path w = path v ∧ life w = life v := by
  let f : Unit ⊕ S12.PrimaryNode → S12.SidePath × ℝ≥0∞ := Sum.elim (fun _ => (path v, 0)) fun w => (path w, life w)
  have hf : Continuous f := Continuous.sumElim continuous_const (by fun_prop)
  have h1 := (hf.tendsto _).comp (tendsto_pi_nhds.1 (P1696.entry_lim r b i) a)
  have h2 := ((hf.tendsto _).comp (r.seq.node l)).mono_left V_le
  obtain ⟨H', g, hF⟩ := r.base
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [along h, along (hF l)] with j h4 ⟨d, h5, _⟩
    have h5 : finiteCaller (x j) l = some d := h5
    rw [h5] at h4
    obtain ⟨d', h6, h7⟩ := Option.bind_eq_some_iff.1 h4
    simp only [Function.comp, h6, Option.map_some, Option.getD_some, callerTree, h7, finitePrimary, h5]
    rfl))
  rw [hv, hw] at h3
  have h3 : (path w, life w) = (path v, life v) := h3
  exact Prod.mk.inj h3

/-- **Every caller below an entry has a seat.** -/
theorem seat (K : Line c P x t H m) {C : ChartCut c} (r : Run c P x (fun _ => m) t C) (hp : P1694.Proper t)
    (hR : ∀ a v, t a = .inr v → P1772.Route (path v) (life v)) (b : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) {w : S12.PrimaryNode}
    (hw : C.2.2 b i a = .inr w) :
    ∃ l v f θ κ I τ, Seat P x t H (fun j => (cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a) w l v f θ κ I τ := by
  -- callers of the tree
  have full : ∀ l, (∀ᶠ j in atTop, ((cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a) = finiteCaller (x j) l) →
      ∃ l v f θ κ I τ, Seat P x t H (fun j => (cutEntry c (x j) (P j) m b i).bind fun d => descendCaller (x j).2.1 d a) w l v f θ κ I τ := by
    intro l h
    obtain ⟨v, hv, -⟩ := K.good.fine.good.node l
    have G0 := K.good.jumps hv
    obtain ⟨e1, e2⟩ := same_node r hv hw h
    have hall : Kept x l (fun _ => 0) = fun _ => True := funext fun k => propext ⟨fun _ => trivial, fun _ I _ => .of_forall fun j => Nat.zero_le _⟩
    refine ⟨l, v, fun _ => 0, 0, seat_of K (hR l v hv) hv (Or.inl ⟨P966.G_zero _, fun j => by simp⟩)
      (by rw [NNReal.coe_zero]; exact ENNReal.toReal_pos G0.life_pos.ne' G0.life_top) ?_ (fun r => ?_) (fun u => by rw [e1, zero_add])
      (by rw [e2, NNReal.coe_zero, sub_zero]; exact (ENNReal.ofReal_toReal G0.life_top).symm) fun k _ τ h0 _ => pos_iff_ne_zero.2 fun h => h0 (by rw [h, P966.G_zero])⟩
    · filter_upwards [h, K.good.full l] with j h1 ⟨d, h2, _⟩
      have h2 : finiteCaller (x j) l = some d := h2
      exact ⟨d, d, _, h1.trans h2, h2, by unfold P872.before; rw [ite_eq_left rfl], .inl ⟨rfl, rfl⟩⟩
    · rw [hall, Nat.nth_true]
      filter_upwards [h, K.good.full (P873.child l r)] with j h1 ⟨e, h2, _⟩ d hd
      have h2 : finiteCaller (x j) (P873.child l r) = some e := h2
      exact ⟨e, (child_get _ (h1.symm.trans hd) r).symm.trans h2, h2⟩
  by_cases hT : TermIndex c b i
  swap
  · rcases sweep_stand K hT with h | ⟨l, h⟩
    · exfalso
      have h1 := tendsto_pi_nhds.1 (P1696.entry_lim r b i) a
      rw [hw] at h1
      obtain ⟨j, ⟨u, hu⟩, h2⟩ := ((h1.eventually (isOpen_range_inr.mem_nhds ⟨w, rfl⟩)).and (along h)).exists
      rw [h2] at hu
      cases hu
    · exact full (P560.below l a) (h.mono fun j hj => by simp only [hj, P560.finiteCaller_below])
  cases a with
  | cons r₀ a =>
    obtain ⟨l, -, -, -, -, -, -, -, h5⟩ := term_stand K hT
    obtain ⟨n, hn⟩ := h5 r₀
    exact full (P560.below (P873.child l n) a) (by
      filter_upwards [hn] with j ⟨d, e, q1, q2, q3⟩
      simp only [q1, Option.bind_some, descendCaller, q2, P560.finiteCaller_below, q3])
  | nil =>
    obtain ⟨i', n, s, hreq, hread⟩ := P1694.read_both (K.real 0) hT
    have g := K.good.base
    have hV := K.legal.at hreq
    obtain ⟨l, v, hv, hf⟩ := follow_at g (m := fun _ => m) K.real hreq
    have hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) l := hf
    have ctx : P1694.Ctx c P x (fun _ => m) t C i' n s l v := ⟨r, hp, hreq, hv, hf⟩
    have hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b i = terminalEntry x (piece c x P m i' (.terminal n s)) :=
      fun x P m => (hread x P m).1
    by_cases hstart : s = .start ∧ sourceOf (t l) ≠ 0
    · -- the fresh caller itself
      refine full l ?_
      filter_upwards [hf, P1694.fresh_iff ctx] with j q1 q2
      obtain ⟨ca, z, hc, ⟨-, -, h5⟩ | ⟨h3, -⟩⟩ := P1694.entry_split ctx hr j
      · have h5 : cutEntry c (x j) (P j) m b i = some ca := h5
        simp only [h5, Option.bind_some, descendCaller]
        exact hc.symm.trans q1
      · exact absurd ⟨by rw [hstart.1]; rfl, (q2 ca hc).2 hstart.2⟩ h3
    -- a stopped caller
    obtain ⟨θ, S⟩ := P1694.site_of ctx hT hr hstart
    obtain ⟨f, θ', hE, -, hs⟩ := P1160.end_of g K.vals hv hf K.legal.positive K.off (hV.mono fun j hj => hj.2.2.2.1)
    have hs : ∀ᶠ j in atTop, requestStep (x j) (P j) (reqs c) m n s = f j := hs
    obtain rfl : θ' = θ := by
      have h1 := (hE.tendsto g hv).mono_left V_le
      refine NNReal.coe_injective (tendsto_nhds_unique (h1.congr' ?_) S.time)
      filter_upwards [along hs] with j hj
      change (f j : ℝ) / F05.peelingTime (P j) = _
      rw [← hj]
    have stops : ∀ᶠ j in atTop, ∃ ca z, cutEntry c (x j) (P j) m b i = some (P1291.stopped (x := (x j).2.1) ca z) ∧ finiteCaller (x j) l = some ca ∧
        P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (f j) = some z := by
      filter_upwards [hs, hf, P1694.fresh_iff ctx] with j h1 h2 q2
      obtain ⟨ca, z, hc, ⟨h3, h4, -⟩ | ⟨-, h3⟩⟩ := P1694.entry_split ctx hr j
      · refine absurd ⟨?_, (q2 ca hc).1 h4⟩ hstart
        by_contra hs0
        have h5 : 0 < requestStep (x j) (P j) (reqs c) m n s := (valid_at (m := fun _ => m) K.real hreq j).2.2.2.2 hs0
        have h3 : requestStep (x j) (P j) (reqs c) m n s = 0 := h3
        omega
      · obtain ⟨a1, a2, a3⟩ := h3
        exact ⟨ca, z, a3, h2.symm.trans a1, by rw [← h1]; exact a2⟩
    refine ⟨l, v, f, θ', seat_of K (hR l v hv) hv hE S.early ?_ (fun r => ?_) (P1694.route S hw) (S.head hw).2.2.2.2 fun k hk τ h0 hτ => ?_⟩
    · filter_upwards [stops] with j ⟨ca, z, h1, h2, h3⟩
      exact ⟨_, ca, z, by simp only [h1, Option.bind_some, descendCaller], h2, h3, .inr rfl⟩
    · filter_upwards [stops, kid_ev K.good hv hE S.early r] with j ⟨ca, z, h1, h2, h3⟩ h4 d hd
      simp only [h1, Option.bind_some, descendCaller, Option.some.injEq] at hd
      subst hd
      exact h4 ca z h2 h3
    · refine P1771.after_late S hw (fun J hJ => ?_) h0 hτ
      filter_upwards [along (hk J hJ), along hs] with j h1 h2
      change requestStep (x j) (P j) (reqs c) m n s ≤ J j
      rw [h2]; exact h1

end CriticalFK.P2142
#print axioms CriticalFK.P2142.seat
