import CriticalFK.P1687Count
import CriticalFK.P1687Marks
import CriticalFK.P1648

/-! P1687: `P1630.Gap6`. Around the length to which the side of a designated bridge falls there is a window of any bounded number of slots which no
earlier coordinate and no slice divides; it has free slots on both sides of the end of the detached part. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h i M : ℕ} {s : F14.Side} {r : MosaicRequest}

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

/-- The length after the jump is large, and so is the number of eaten slots. -/
theorem big (K : ℕ) : ∀ᶠ j in atTop, (K : ℤ) ≤ len' p ω h m n i s j ∧ len' p ω h m n i s j + K ≤ sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s := by
  have C := cls A.spot.env.set n
  have k0 : KK p ω h m n (len' p ω h m n i s) := seen_len (.after A.get A.adr A.jump) s
  have o1 : Old p ω h m n (Early p ω h m n i) fun j => (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s : ℤ) :=
    old_len A.cut (.of_forall fun _ => le_rfl) s
  refine Filter.Eventually.and ?_ ?_
  · rcases C.sharp (C.sub k0 (C.const 0)) with k | k | k
    · exact (star A.spot A.here A.get A.adr A.jump A.less (Old.const 0) k).elim
    · exact (k.eventually_ge_atTop (K : ℤ)).mono fun j hj => by simpa using hj
    · obtain ⟨j, hj⟩ := (k.eventually_lt_atBot 0).exists
      simp only [sub_zero, len'] at hj; omega
  · rcases C.sharp (C.sub k0 o1.kk) with k | k | k
    · exact (star A.spot A.here A.get A.adr A.jump A.less o1 k).elim
    · obtain ⟨j, hj, hl⟩ := ((k.eventually_gt_atTop 0).and A.less).exists
      simp only [len'] at hj; omega
    · exact (k.eventually_le_atBot (-(K : ℤ))).mono fun j hj => by omega

/-- **Nothing divides the window.** -/
theorem pure {ε : ℚ} (hi : (mosaicRequests h)[i]? = some (.bridge n ε)) (M : ℕ) :
    ∀ᶠ j in atTop, Pure (p.finite j ω) (p.scale j) m h i n (stp p ω h m n (.beforeJump i) j) (Win p ω h m n i s M j) := by
  have E := A.spot.env
  have fin : ∀ Q : ℕ → ℕ → Prop, (∀ k, ∀ᶠ j in atTop, Q j k) → ∀ᶠ j in atTop, ∀ k < (mosaicRequests h).length, Q j k := fun Q hQ => by
    have := (Finset.eventually_all (Finset.range (mosaicRequests h).length) (l := atTop) (p := fun k j => Q j k)).2 fun k _ => hQ k
    exact this.mono fun j hj k hk => hj k (Finset.mem_range.2 hk)
  have lt : ∀ {k : ℕ} {r : MosaicRequest}, (mosaicRequests h)[k]? = some r → k < (mosaicRequests h).length := fun hk => (List.getElem?_eq_some_iff.1 hk).1
  have R1 := fin (fun j k => ∀ r, (mosaicRequests h)[k]? = some r → r.isChunk = true → ∀ o,
      Uni (Win p ω h m n i s M j) (P880.chunkSlots (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m k r) o)) fun k => by
    by_cases hk : ∃ r, (mosaicRequests h)[k]? = some r ∧ r.isChunk = true
    · obtain ⟨r, hk, hr⟩ := hk
      filter_upwards [A.uni_chunk (M := M) hk hr true, A.uni_chunk (M := M) hk hr false] with j a b r' hk' _ o
      cases hk.symm.trans hk'
      cases o; exacts [b, a]
    · exact .of_forall fun j r h1 h2 => (hk ⟨r, h1, h2⟩).elim
  have R2 := fin (fun j k => ∀ a t u v, (mosaicRequests h)[k]? = some (.sweep a t u) → (v = t ∨ v = u) →
      (a.length < n.length ∨ a.length = n.length ∧ stp p ω h m a v j ≤ stp p ω h m n (.beforeJump i) j) →
      ∀ (s' : F14.Side) w, mosaicState (p.finite j ω) a (stp p ω h m a v j) = some w → Uni (Win p ω h m n i s M j) (w.frame.sideList s')) fun k => by
    by_cases hk : ∃ a t u, (mosaicRequests h)[k]? = some (.sweep a t u)
    · obtain ⟨a, t, u, hk⟩ := hk
      have hm := List.mem_of_getElem? hk
      have hq : Named (mosaicRequests h) a := named_of_occurs (occurs_of hk (by rintro ⟨_, _, h⟩; cases h))
      have both := sweep_states (m := m) (ω := ω) E hk
      have l1 : Live p ω h m a t := both.mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩
      have l2 : Live p ω h m a u := both.mono fun j ⟨c, z, w, h1, h2, _, h3, _⟩ => ⟨c, w, h1, h2, h3⟩
      filter_upwards [A.uni_sides (M := M) hq (.sweep_first hm) l1 .left, A.uni_sides (M := M) hq (.sweep_first hm) l1 .right,
        A.uni_sides (M := M) hq (.sweep_last hm) l2 .left, A.uni_sides (M := M) hq (.sweep_last hm) l2 .right] with j b1 b2 b3 b4 a' t' u' v hk' hv hle s' w hw
      cases hk.symm.trans hk'
      rcases hv with rfl | rfl <;> cases s'
      exacts [b1 hle w hw, b2 hle w hw, b3 hle w hw, b4 hle w hw]
    · exact .of_forall fun j a t u v h1 => (hk ⟨a, t, u, h1⟩).elim
  have R3 := fin (fun j k => ∀ a ε', (mosaicRequests h)[k]? = some (.bridge a ε') → k ≠ i →
      (a.length < n.length ∨ a.length = n.length ∧ stp p ω h m a (.beforeJump k) j ≤ stp p ω h m n (.beforeJump i) j) →
      ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m a k z e → Uni (Win p ω h m n i s M j) e.child.boundary) fun k => by
    by_cases hk : ∃ a ε', (mosaicRequests h)[k]? = some (.bridge a ε') ∧ k ≠ i
    · obtain ⟨a, ε', hk, hne⟩ := hk
      filter_upwards [A.uni_bridge (M := M) hk hi hne] with j b a' ε'' hk' _
      cases hk.symm.trans hk'
      exact b
    · exact .of_forall fun j a ε' h1 h2 => (hk ⟨a, ε', h1, h2⟩).elim
  have R4 := fin (fun j k => ∀ r, (mosaicRequests h)[k]? = some r → ¬ IsCentral r → ∀ J ≤ r.address.length,
      poolBirth (p.finite j ω) r.address = r.address.take J → (r.address.take J).length ≤ n.length →
      ∀ c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1), mosaicCaller (p.finite j ω) (r.address.take J) = some c →
        Uni (Win p ω h m n i s M j) (c.disk.boundary.take c.sourceIndex) ∧
        ∀ N t, targetPoolIndex (p.finite j ω) r.address = some N → c.targetAt (p.finite j ω).2.1 N = some t →
          Uni (Win p ω h m n i s M j) (c.originalRim.take (c.originalRim.idxOf t))) fun k => by
    by_cases hk : ∃ r, (mosaicRequests h)[k]? = some r ∧ ¬ IsCentral r
    · obtain ⟨r, hk, hc⟩ := hk
      have := (Finset.eventually_all (Finset.range (r.address.length + 1))).2 fun J _ => A.uni_marks hk hc J M
      filter_upwards [this] with j b r' hk' _ J hJ
      cases hk.symm.trans hk'
      exact b J (Finset.mem_range.2 (Nat.lt_succ_of_le hJ))
    · exact .of_forall fun j r h1 h2 => (hk ⟨r, h1, h2⟩).elim
  filter_upwards [R1, R2, R3, R4] with j a1 a2 a3 a4
  exact ⟨fun k r hk => a1 k (lt hk) r hk, fun k a t u v hk => a2 k (lt hk) a t u v hk, fun k a ε' hk => a3 k (lt hk) a ε' hk, fun k r hk => a4 k (lt hk) r hk⟩
end Jmp

/-- **One designated bridge.** -/
theorem bridge_window (S : Spot p ω h m) {ε : ℚ} (hi : (mosaicRequests h)[i]? = some (.bridge n ε)) (K : ℕ) :
    ∀ᶠ j in atTop, ∃ (W : Set ℕ) (z : _) (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) (s : F14.Side) (k : ℕ),
      jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k ∧
      Pure (p.finite j ω) (p.scale j) m h i n (stp p ω h m n (.beforeJump i) j) W ∧ z.Valid ∧
      K ≤ (z.frame.sideList s).length - k ∧ (z.frame.sideList s).length - k + K ≤ (z.frame.sideList s).length ∧
      ∀ u v, (z.frame.sideList s).length - k ≤ u + K → u < (z.frame.sideList s).length - k + K → (z.frame.sideList s)[u]? = some v → v ∈ W := by
  obtain ⟨s, B⟩ := bridge_band (m := m) (ω := ω) S.env hi
  have A : Jmp p ω h m n i (.bridge n ε) s := ⟨S, hi, rfl, rfl, B.mono fun j ⟨c, z, e, k, _, _, _, h1, _⟩ => by omega⟩
  filter_upwards [B, A.pure hi (K + 1), A.big (K + 2), A.win_mem 0] with j ⟨c, z, e, k, h1, h2, h3, h4, _⟩ H ⟨h5, h6⟩ ⟨_, z', _, _, h7, h8, _⟩
  cases h2.1.symm.trans h7
  have h9 := sideLen_eq h2.1 (s := s)
  have h9 : sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s = (z.frame.sideList s).length := h9
  simp only [len'] at h5 h6
  refine ⟨_, z, e, s, k, h2, h3, H, h8, by omega, by omega, fun u v h10 h11 h12 => ⟨z, h2.1, u, ?_, ?_, h12⟩⟩
  · simp only [len']; push_cast; omega
  · simp only [len']; push_cast; omega

/-- **One sample.** -/
theorem spot_uncut {c : FiniteChartCode} (S : Spot p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∀ᶠ j in atTop, P1630.Uncut c (p.finite j ω) (p.scale j) m := by
  have all : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ n ε, (mosaicRequests c.key.requests)[i]? = some (.bridge n ε) →
      ∃ (W : Set ℕ) (z : _) (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) (s : F14.Side) (k : ℕ),
      jumpAt (p.finite j ω) (p.scale j) c.key.requests m n i z e ∧ e.step = .bridge s k ∧
      Pure (p.finite j ω) (p.scale j) m c.key.requests i n (stp p ω c.key.requests m n (.beforeJump i) j) W ∧ z.Valid ∧
      P1686.few c + 1 ≤ (z.frame.sideList s).length - k ∧ (z.frame.sideList s).length - k + (P1686.few c + 1) ≤ (z.frame.sideList s).length ∧
      ∀ u v, (z.frame.sideList s).length - k ≤ u + (P1686.few c + 1) → u < (z.frame.sideList s).length - k + (P1686.few c + 1) →
        (z.frame.sideList s)[u]? = some v → v ∈ W := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    by_cases hi : ∃ n ε, (mosaicRequests c.key.requests)[i]? = some (.bridge n ε)
    · obtain ⟨n, ε, hi⟩ := hi
      filter_upwards [bridge_window S hi (P1686.few c + 1)] with j b n' ε' hi'
      cases hi.symm.trans hi'
      exact b
    · exact .of_forall fun j n ε h1 => (hi ⟨n, ε, h1⟩).elim
  filter_upwards [all, hR] with j all hx i k q z e s k' hkey hq hz he hs hpe
  have hF := P865.fine_of hx.1
  obtain ⟨n', a, ε, h1, h2⟩ := P876.bridge_key (c := c) (i := i) (by rw [hkey]; rfl)
  cases hkey.symm.trans h1
  obtain ⟨W, z', e', s', k'', g1, g2, H, g3, g4, g5, g6⟩ := all k (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h2).1) a ε h2
  obtain ⟨z1, e1, f1, f2, f3, f4⟩ := jump_before h2 rfl (hF.valid k _ h2)
  have hg : (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[k]? =
      some (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m k (.bridge a ε)) := by
    rw [pieces_get, pieceAt, h2]; rfl
  cases hg.symm.trans hq
  cases f3.symm.trans hz
  cases f4.symm.trans he
  have hb : requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a (.beforeJump k) =
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m k (.bridge a ε)).first := by
    have hd : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a k = _ := (jump_first rfl h2 (hF.valid k _ h2)).1
    simp [requestStep, hd]
  obtain ⟨g7, g8⟩ := g1
  rw [hb] at g7 g8
  cases g7.symm.trans f1
  cases g8.symm.trans f2
  cases g2.symm.trans hs
  have nd : (z.frame.sideList s).Nodup := P1343.state_side ⟨a, _, f1⟩ s
  set N := (z.frame.sideList s).length - k' with hN
  -- a free slot on each side
  obtain ⟨v1, t1, t2⟩ := P1686.exists_free hx (l := ((z.frame.sideList s).drop N).take (P1686.few c + 1))
    (nd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))) (by rw [List.length_take, List.length_drop]; omega)
  obtain ⟨v2, t3, t4⟩ := P1686.exists_free hx (l := ((z.frame.sideList s).drop (N - (P1686.few c + 1))).take (P1686.few c + 1))
    (nd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))) (by rw [List.length_take, List.length_drop]; omega)
  obtain ⟨u1, w1⟩ := List.mem_iff_getElem?.1 t1
  obtain ⟨u2, w2⟩ := List.mem_iff_getElem?.1 t3
  rw [List.getElem?_take] at w1 w2
  split_ifs at w1 with l1
  split_ifs at w2 with l2
  rw [List.getElem?_drop] at w1 w2
  obtain ⟨r1, r2⟩ := H.counts hx h2 (g6 _ _ (by omega) (by omega) w1) (g6 _ _ (by omega) (by omega) w2)
  refine ⟨v1, v2, _, _, Nat.le_add_right _ _, w1, by omega, w2, t2, t4, fun o r _ => r1 o r, fun l hl hle => ?_⟩
  refine r2 _ (List.getElem_mem l.isLt) (fun h => hl (P1689.key_once hx (by intro b j; simp) hkey h)) (by rw [← hkey]; exact hle)

/-- **`P1630.Gap6`.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap6 := by
  intro Ω _ p hp B b _ c bound
  have hE : P965.Extraction p := by
    rcases hp with h | ⟨n, h, -⟩
    · exact .inl h.1
    · exact .inr ⟨n, h⟩
  have hm := hp.limits
  have X : P964.Ext p := by
    rcases hE with h | ⟨n, h⟩
    · exact P964.ext_raw hT hF ⟨h, hm⟩
    · exact P964.ext_exact hT hF h
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  have t0 := P1648.tame_false hT hF
  have tt : P1645.SeenTame true := P1681.Gap8_of hT hF t0
  have h1 := P1674.Gap1_of hT hF
  have h2 := P1675.Gap2_of
  filter_upwards [P1644.set3_ae hT hF hE hm, hb, t0 Ω p hE hm c.key.requests, P1681.generic_ae p X.finite c.key.requests,
    P1645.setting_ae hT hF tt hE hm c.key.requests, P1648.tops_fixed hT hF Ω p hE hm c.key.requests,
    P1680.site_ae hT hF h1 (P1645.equal_of hT hF h1) (P1677.Gap4_of P1676.Gap3_of h2) (P1679.Gap6_of hT hF P1678.Gap5_of) h2 hE hm c.key.requests]
    with z a1 a2 a3 a4 a5 a6 a7 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.2.1.mono fun j hj => hj.2
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  exact spot_uncut ⟨⟨a5 ha, ha, a6 ha⟩, a7 ha, ⟨a1.ready, a2, ha, a3 ha, a4⟩, a1⟩ hR

end CriticalFK.P1687
#print axioms CriticalFK.P1687.Gap6_of
