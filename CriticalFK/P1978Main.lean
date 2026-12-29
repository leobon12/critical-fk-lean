import CriticalFK.P1978Parent
import CriticalFK.P1944Plan
import CriticalFK.P1853Over

/-! P1978: **the walls of the signed field as a tree** (`P1944.WallTree`), the seven clauses and `Gap5_of`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1978
open S10 P202 P209 P214 P223 P231 P1944
open S11 (comparisonWalls wallTrace QuantumChart)

variable {J : AuxiliaryField} (G : Good J) {r w w' : ℕ} {R W W' X Y : Wall} {s s' t u : Side} {a a' : List ℕ}

theorem trace_at (h : comparisonWalls J r = some R) : wallTrace (comparisonWalls J) r = R.loop.trace := by simp [wallTrace, h]

/-- The field of a node is a piece of the lift at its wall. -/
theorem node_field (J : AuxiliaryField) (W : Wall) (s : Side) (a : List ℕ) :
    (swp J W s a).field = restrictField (swp J W s a).domain (liftAtWall J W) :=
  (from_field _ _ _ _ a).trans (MoT.S03S2.rest_rest (from_domain_le _ _ _ _ a) le_top _)

section
include G

theorem occ (h : comparisonWalls J w = some W) (hp : WallParity false W) : Occurs (walls false J) W := occurs_of G.fair h hp

theorem num_unique (h : comparisonWalls J w = some W) (hp : WallParity false W) (h' : comparisonWalls J w' = some W) : w = w' :=
  P1853.slot_unique G.nice h hp h' hp rfl

theorem number (hX : Occurs (walls false J) X) : ∃ x, comparisonWalls J x = some X ∧ WallParity false X := by
  obtain ⟨n, hn⟩ := hX
  exact ⟨2 * n + 1, (P220.comparisonWalls_odd _ _).trans hn, ((G.nice.valid false).1 _ ⟨_, hn⟩).2.1⟩

omit G in
theorem canon_away (hR : comparisonWalls J r = some R) (h : Canon J r w s a W) : Away R W s := by
  rcases h.away with e | e
  · subst e; exact .inl (Option.some_injective _ (h.wall.symm.trans hR))
  · exact .inr (trace_at hR ▸ e)

/-- A wall which sees the central wall from outside is a node. -/
theorem canon_of (hR : comparisonWalls J r = some R) (hp : WallParity false R) (hX : Occurs (walls false J) X) (ha : Away R X t) :
    ∃ x, Canon J r x t [] X := by
  obtain ⟨x, h1, h2⟩ := number G hX
  refine ⟨x, h1, h2, ?_, rfl, ⟨0, rfl⟩⟩
  rcases ha with rfl | h
  · exact .inl (num_unique G h1 h2 hR)
  · exact .inr ((trace_at hR).symm ▸ h)

/-- **Two nodes with one domain which is the side of a wall.** -/
theorem same_side_node (hW : Occurs (walls false J) W) (hW' : Occurs (walls false J) W') (hp : (swp J W s a).present = true)
    (hp' : (swp J W' s' a').present = true) (hd : (swp J W s a).domain = (swp J W' s' a').domain) (hX : Occurs (walls false J) X)
    (hD : (swp J W s a).domain = sideWindow X t) : SameNode (swp J W s a) (swp J W' s' a') := by
  have hT : P209.Tame (swp J W s a).domain := hD ▸ (G.nice.side false X hX t).tame
  obtain ⟨-, hg⟩ := gap_spec G.nice hW' hW
  set κ := P209.gap J W' W
  have r1 := (G.read W hW s a hp).1 hT
  have r2 := (G.read W' hW' s' a' hp').1 (hd ▸ hT)
  have f1 := node_field J W s a
  have f2 := node_field J W' s' a'
  generalize swp J W s a = N at hd hT r1 r2 f1 f2 ⊢
  generalize swp J W' s' a' = N' at hd r2 f2 ⊢
  obtain ⟨D, m, T, p, v⟩ := N
  obtain ⟨D', m', T', p', v'⟩ := N'
  simp only at hd hT r1 r2 f1 f2
  subst hd
  subst f1 f2
  rw [restrict_read le_rfl hT] at r1 r2
  refine ⟨rfl, κ, ?_, reads_unique r2 (reads_shift hT (fun φ _ => hg φ) r1)⟩
  show restrictField D (liftAtWall J W') = shift (restrictField D (liftAtWall J W)) κ
  rw [← IGBlueprint.Lib.N21_2.restrict_shift le_top]
  refine congrArg _ (DFunLike.ext _ _ fun φ => ?_)
  rw [Lib.N21_2.shift_apply, hg φ]

/-- Live nodes with one domain, not the sides themselves, are nodes of one side. -/
theorem live_same (hRo : Occurs (walls false J) R) (hW : Occurs (walls false J) W) (hW' : Occurs (walls false J) W')
    (hA : Away R W s) (hA' : Away R W' s') (ha : a ≠ []) (hl : Live (swp J W s a)) (ha' : a' ≠ []) (hl' : Live (swp J W' s' a'))
    (hd : (swp J W s a).domain = (swp J W' s' a').domain) : W = W' ∧ s = s' := by
  have hS := G.nice.valid false
  obtain ⟨z, hz⟩ := node_nonempty G.fair hW s hl.1
  have h1 := (mem_win G hW).1 (swp_le J W s a hz)
  have h2 := (mem_win G hW').1 (swp_le J W' s' a' (hd ▸ hz))
  by_cases e : W.loop = W'.loop
  · obtain rfl := P357.occ_eq hS hW hW' e
    refine ⟨rfl, ?_⟩
    rcases P209.side_cases s' s with h | rfl
    · exact h
    · exact ((P209.sides (G.valid hW) s').disj.le_bot ⟨h2, h1⟩).elim
  exfalso
  have key : ∀ {W W' : Wall} {s s' : Side} {a a' : List ℕ}, Occurs (walls false J) W → Occurs (walls false J) W' → W.loop ≠ W'.loop →
      a ≠ [] → Live (swp J W s a) → (swp J W s a).domain = (swp J W' s' a').domain → z ∈ points (swp J W s a).domain →
      W'.side s' ⊆ W.side s → False := by
    intro W W' s s' a a' hW hW' e ha hl hd hz hs
    refine active_not_wall G.fair hW ha hl hW' (t := s') (Subset.antisymm ?_ ?_)
    · refine fold_conn (win_conn G hW' s') a _ hl.1 ((P1864.side_sub G.nice hW hW').2 hs)
        (fun b hb => drawn_miss G.fair.good hW hW' e hs b hb) ⟨z, ?_, hz⟩
      exact swp_le J W' s' a' (hd ▸ hz)
    · rw [hd]; exact swp_le J W' s' a'
  rcases nested hS hW hW' hRo e hA hA' ⟨_, h1, h2⟩ with h | h
  · exact key hW hW' e ha hl hd hz h
  · exact key hW' hW (Ne.symm e) ha' hl' hd.symm (hd ▸ hz) h

/-- **The clauses.** -/
theorem tree_of (hR : comparisonWalls J r = some R) (hp : WallParity false R) : WallTree J r := by
  have hS := G.nice.valid false
  have hRo := occ G hR hp
  have h0 := heightGap_pos
  have live : ∀ w s a W, Canon J r w s a W → (Live (swp J W s a) ↔ (swp J W s a).mean = baseMean W s) := by
    intro w s a W h
    refine ⟨fun hl => (P1864.live_mean G.fair (occ G h.wall h.parity) a hl).1 h.even, fun hm => ⟨h.present, ?_⟩⟩
    rcases List.eq_nil_or_concat a with e | ⟨b, i, e⟩
    · subst e; rfl
    · obtain rfl : a = b ++ [i] := by simpa using e
      have h1 := h.present
      rw [swp_snoc] at h1 hm ⊢
      exact (child_flags h1).2.2.2 ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have pres : ∀ {W : Wall} {s : Side} {a b : List ℕ}, (swp J W s (a ++ b)).present = true → (swp J W s a).present = true := by
    intro W s a b h
    rw [swp_append] at h
    exact foldl_present _ _ _ h
  refine ⟨?_, ?_, live, ?_, ?_, ?_, ?_⟩
  · -- tame
    intro w s a W h q hf
    have hW := occ G h.wall h.parity
    refine ⟨hf, fun z hz => P227.rim_ne hf (G.read W hW s a h.present).2 hz, fun _ => ?_⟩
    have hWv := G.valid hW
    obtain ⟨x, hx⟩ := (P209.sides hWv s).connB.nonempty
    have hO := P209.side_open hWv s.opp
    obtain ⟨v, hv⟩ : ∃ v : ℂ, pt v ∈ W.side s.opp := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open hO ⟨x, hx⟩
    refine ⟨v, fun h2 => ?_⟩
    rw [← closure_image] at h2
    obtain ⟨y, ⟨hy, hy0⟩, hy2⟩ := _root_.mem_closure_iff.1 h2 (W.side s.opp \ {pole}) (hO.sdiff isClosed_singleton)
      ⟨hv, fun h => OnePoint.coe_ne_infty v h⟩
    rcases P227.embed_sub hf hy2 with ⟨c, hc, rfl⟩ | h3
    · exact (P209.sides hWv s).disj.le_bot ⟨(mem_win G hW).1 (swp_le J W s a hc), hy⟩
    · exact hy0 h3
  · -- int
    exact fun w s a W h => present_int G.fair (occ G h.wall h.parity) s a h.present
  · -- term
    intro w s a W h hl s' h2 hps hm
    have hW := occ G h.wall h.parity
    have hC : Canon J r w s (a ++ s') W :=
      ⟨h.wall, h.parity, h.away, hps, by rw [List.length_append, h2]; exact h.even.add ⟨1, rfl⟩⟩
    have hb := (live w s a W h).1 hl
    have hn : ¬Live (swp J W s (a ++ s')) := fun hl' => hm (((live _ _ _ _ hC).1 hl').trans hb.symm)
    obtain ⟨X, t, hE, hD⟩ := term_edge G hW hps hn
    obtain ⟨x, hX⟩ := canon_of G hR hp hE.1.1 (away_sub hS hW (canon_away hR h) hE.1.2.2)
    refine ⟨x, t, X, hX, same_side_node G hW hE.1.1 hps rfl hD hE.1.1 hD, ?_⟩
    -- the mean of the finished node
    have hside := G.nice.side false X hE.1.1 t
    have hr := (G.read W hW s _ hps).1 (hD ▸ hside.tame)
    rw [node_field, restrict_read le_rfl (hD ▸ hside.tame), hD] at hr
    have e1 : (swp J W s (a ++ s')).mean * heightGap = X.datum t + P209.gap J W X :=
      reads_unique hr (reads_shift hside.tame (fun φ _ => (gap_spec G.nice hW hE.1.1).2 φ) hside.self)
    have e2 := P1864.sign_both G.nice hW (G.both W hW s) hE
    have e3 := P1864.datum_sign X t
    have e4 : (swp J W s a).mean * heightGap = W.datum s := by rw [hb]; unfold baseMean; field_simp
    have e5 : (swp J W s (a ++ s')).mean * heightGap = (swp J W s a).mean * heightGap + t.sign * (2 * heightGap) := by
      rw [e1, e2, e3, e4]; ring
    have e6 : (swp J W s (a ++ s')).mean = (swp J W s a).mean + t.sign * 2 := by
      refine mul_right_cancel₀ h0.ne' ?_
      rw [e5]; ring
    rw [e6]
    cases t <;> simp [Side.sign]
  · -- same
    intro w s a W w' s' a' W' h h' hd
    have hW := occ G h.wall h.parity
    have hW' := occ G h'.wall h'.parity
    by_cases c1 : a = []
    · subst c1; exact same_side_node G hW hW' h.present h'.present hd hW rfl
    by_cases c2 : a' = []
    · subst c2; exact same_side_node G hW hW' h.present h'.present hd hW' hd
    by_cases c3 : Live (swp J W s a)
    swap
    · obtain ⟨X, t, hE, hD⟩ := term_edge G hW h.present c3
      exact same_side_node G hW hW' h.present h'.present hd hE.1.1 hD
    by_cases c4 : Live (swp J W' s' a')
    swap
    · obtain ⟨X, t, hE, hD⟩ := term_edge G hW' h'.present c4
      exact same_side_node G hW hW' h.present h'.present hd hE.1.1 (hd.trans hD)
    obtain ⟨rfl, rfl⟩ := live_same G hRo hW hW' (canon_away hR h) (canon_away hR h') c1 c3 c2 c4 hd
    have m1 := (live _ _ _ _ h).1 c3
    have m2 := (live _ _ _ _ h').1 c4
    have f1 := node_field J W s a
    have f2 := node_field J W s a'
    have hm := m2.trans m1.symm
    generalize swp J W s a = N at hd f1 hm ⊢
    generalize swp J W s a' = N' at hd f2 hm ⊢
    obtain ⟨D, m, T, p, v⟩ := N
    obtain ⟨D', m', T', p', v'⟩ := N'
    simp only at hd f1 f2 hm
    subst hd
    subst f1 f2 hm
    exact ⟨rfl, 0, (IGBlueprint.Lib.N25_2Pin.shift_zero _).symm, (add_zero _).symm⟩
  · -- name
    intro w s W w' s' W' h hq h' hq' hd
    obtain ⟨rfl, rfl⟩ := win_inj G (occ G h hq) (occ G h' hq') (congrArg points hd)
    exact ⟨num_unique G h hq h', rfl⟩
  · -- ind
    intro P p0 p1 p2
    -- below one side
    have down : ∀ w s W, comparisonWalls J w = some W → P w s [] → ∀ n a, a.length = 2 * n → Canon J r w s a W → P w s a := by
      intro w s W hw hP n
      induction n with
      | zero => intro a ha _; rw [List.length_eq_zero_iff.1 ha]; exact hP
      | succ n ih =>
        intro a ha hC
        have e : a = a.take (2 * n) ++ a.drop (2 * n) := (List.take_append_drop _ a).symm
        have l1 : (a.take (2 * n)).length = 2 * n := by rw [List.length_take]; omega
        have l2 : (a.drop (2 * n)).length = 2 := by rw [List.length_drop]; omega
        have hps := hC.present
        rw [e] at hps
        have hC' : Canon J r w s (a.take (2 * n)) W := ⟨hC.wall, hC.parity, hC.away, pres hps, by rw [l1]; exact even_two_mul n⟩
        have hl : Live (swp J W s (a.take (2 * n))) := by
          rw [swp_append] at hps
          obtain ⟨j, b, hb⟩ := List.exists_cons_of_ne_nil (l := a.drop (2 * n)) (fun h => by rw [h] at l2; simp at l2)
          rw [hb] at hps
          exact (fold_child hps).1
        rw [e]
        exact p1 w s _ W _ hC' hl (ih _ l1 hC') l2 hps
    -- all walls
    have all : ∀ X t, Occurs (walls false J) X → Away R X t → ∀ x, comparisonWalls J x = some X → P x t [] := by
      refine chain G hRo (P := fun X t => ∀ x, comparisonWalls J x = some X → P x t []) ?_ ?_
      · intro s x hx
        rw [← num_unique G hR hp hx]; exact p0 s
      · intro W s X t hW hA hE hP x hx
        obtain ⟨w, hC⟩ := canon_of G hR hp hW hA
        obtain ⟨a, a1, a2, -, a4⟩ := edge_node G hW hE
        have hCa : Canon J r w s a W := ⟨hC.wall, hC.parity, hC.away, a2, a1⟩
        obtain ⟨n, hn⟩ := a1
        have hPa := down w s W hC.wall (hP w hC.wall) n a (by omega) hCa
        obtain ⟨x', hX⟩ := canon_of G hR hp hE.1.1 (away_sub hS hW hA hE.1.2.2)
        rw [← num_unique G hX.wall hX.parity hx]
        exact p2 w s a W x' t X hCa hPa hX a4
    intro w s a W hC
    obtain ⟨n, hn⟩ := hC.even
    exact down w s W hC.wall (all W s (occ G hC.wall hC.parity) (canon_away hR hC) w hC.wall) n a (by omega) hC

end

/-- **The walls of the signed field as a tree.** -/
theorem Gap5_of : CriticalFK.P1944.Gap5 := fun h6 => by
  filter_upwards [ae_good h6] with J G r R hR hp using tree_of G hR hp

end CriticalFK.P1978
#print axioms CriticalFK.P1978.Gap5_of
