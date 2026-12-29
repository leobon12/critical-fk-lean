import CriticalFK.P2260Free
import CriticalFK.P2257

/-! P2260, part 4: what a requested bridge consumes, at the names of the tree (`bridge_ev`): the active slot and the partner slot, on the side of the jump. The active slot stands on no interface of a passage away from its number 0 (`not_active`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P2179 P2250 P1647

open P1798 (sg ev_lt state_ex state_next state_len)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2220 (side_len)
open P2036 (nd)


variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h j₀ : ℕ} {u : MosaicMarks}

theorem fresh_side (x : PalmSample) (k : Fin 2) (z : PeelState (ST1.representative x.2.1.1.1)) (E : List ℕ) :
    ((z.freshSides E)[(k : ℕ)]?).getD [] = (sideLabels z.frame (sg k)).filter fun a => a.1 ∉ E := by
  fin_cases k <;> rfl

theorem sg_inj {k l : Fin 2} (h : sg k = sg l) : k = l := by
  fin_cases k <;> fin_cases l <;> first | rfl | exact absurd h (by simp [sg])

/-- **What a requested bridge consumes.** -/
theorem bridge_ev (S : Still y ω) (hl : P1311.Legal y.primary ω u h) {A c : S12.Address} {ε : ℚ} (hr : (mosaicRequests h)[j₀]? = some (.bridge A ε)) (hf : P873.Follows y.primary ω A c)
    {m : ℕ} {κ : Fin 2} {τ : ℝ≥0} (hs : (nd (surfaceInput y ω) (kid c m)).2.1 = false) (hJ : P2067.JumpIs (surfaceInput y ω) (mosaicRequests h) u j₀ A c m κ τ) :
    ∃ I, P1847.Kid y.primary ω c (nd (surfaceInput y ω) c) τ I m ∧ ∀ᶠ j in atTop, requestStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A (.beforeJump j₀) = I j ∧
      ∃ v z e, requestState (y.primary.finite j ω) c (I j) = some z ∧ (requestTrace (y.primary.finite j ω) c)[I j]? = some e ∧ Sit (y.primary.finite j ω) c (I j) (sg κ) (len y.primary ω c j (I j + 1) κ + 1) v ∧
        v ∉ e.after.disk.boundary ++ e.child.boundary ∧ ∀ (l : Fin 2) w d, (w,d) ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (j₀,false,(l : ℕ)) ↔ d = 0 ∧ (w = z.frame.active ∨ (l = κ ∧ w = v)) := by
  have F := S.calm.ready.facts
  have g := S.calm.fit.sam.fine.base
  have hP := g.scale
  have hw := F.tree.node c
  obtain ⟨hb, I, hI, des, -⟩ := P2136.jump_step S.calm.fit hf hJ
  obtain ⟨I', hI', hk'⟩ := P2078.kid_of S.calm.fit hb
  have eI := P1374.At.same g hw hI hI'
  have hG := (F.jump_of hb).1
  obtain ⟨b5, b4, b3, b6⟩ := jump_lim S hb
  rw [hs] at b6
  simp only [Bool.false_eq_true, ite_false] at b6
  have nb := P143.leftNeBot b4
  have hL := leftLim_eq_of_tendsto b6
  have lB : Tendsto (fun j => (len y.primary ω c j (I j) κ : ℝ) / y.primary.scale j) atTop (𝓝 _) := lim_before g hw b5 hG hI le_rfl (at_tendsto g hw hI) (.of_forall fun _ => le_rfl) κ
  have lA : Tendsto (fun j => (len y.primary ω c j (I j + 1) κ : ℝ) / y.primary.scale j) atTop (𝓝 _) :=
    lim_after g hw b5 hG hI le_rfl ((at_next hG hI).tendsto g hw) (.of_forall fun _ => Nat.lt_succ_self _) κ
  have room := ev_lt hP (P2217.add_lim hP 1 lA) lB (by change sideOf (nd (surfaceInput y ω) c) κ τ < Function.leftLim (sideOf (nd (surfaceInput y ω) c) κ) τ; rw [hL]; linarith)
  refine ⟨I, ⟨hI, by filter_upwards [hk', eI] with j k1 k2; rw [k2]; exact k1⟩, ?_⟩
  filter_upwards [des, hl.at hr, hf, room] with j k1 k2 k3 k4
  have k4 : len y.primary ω c j (I j + 1) κ + 1 < len y.primary ω c j (I j) κ := by exact_mod_cast k4
  obtain ⟨z, e, h1, h2, h3, h4, h5⟩ := P1647.jump_read hr rfl k2
  change designatedStep _ _ _ _ A _ = _ at h1
  change mosaicState _ A _ = _ at h2
  change (mosaicTrace _ A)[_]? = _ at h3
  rw [Option.some.inj (h1.symm.trans k1)] at h2 h3
  have h2' := h2
  have h3' := h3
  rw [P873.state_same k3] at h2'
  rw [P873.trace_same k3] at h3'
  obtain ⟨c', hc'⟩ := P2222.caller_of h3
  have hst := (P872.step_data hc' h3)
  obtain ⟨z', hz', hpe, -⟩ := hst
  cases h2.symm.trans hz'
  have hst := hpe.2.2.2.1
  rw [state_len h2', state_len (state_next h3')] at hst
  obtain ⟨r1, r2⟩ := P1798.bridge_of (i := κ) hst k4
  have h0 : 0 < (mosaicTrace (y.primary.finite j ω) A).length := (Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 h3).1
  obtain ⟨q1, q2, q3, q4⟩ := bridge_eats hc' h0 h2 h3 r1
  have e1 : (z.frame.sideList (sg κ)).length = len y.primary ω c j (I j) κ := side_len (i := κ) h2'
  have e2 : (e.after.frame.sideList (sg κ)).length = len y.primary ω c j (I j + 1) κ := side_len (i := κ) (state_next h3')
  rw [e2] at q4
  obtain ⟨v, hv⟩ : ∃ v, (z.frame.sideList (sg κ))[len y.primary ω c j (I j + 1) κ + 1]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [e1]; exact k4)⟩
  have hvn := (q4 _ _ _ hv).2 ⟨rfl, rfl⟩
  refine ⟨?_, v, z, e, h2', h3', ⟨z, h2', hv⟩, hvn, fun l w d => ?_⟩
  · simp only [requestStep, k1, Option.getD_some]
  have e3 : (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u j₀ (.bridge A ε)).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
    unfold MosaicPiece.inputs; rw [P865.request_eq, h4, h5]; rfl
  have e4 : chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (j₀,false,(l : ℕ)) = ((sideLabels z.frame (sg l)).filter fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary).map fun a => (a.1, 0) := by
    rw [interface_eq _ _ hr]
    simp only [Bool.false_eq_true, ite_false]
    rw [e3, List.getElem?_map, ← fresh_side]
    cases (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[(l : ℕ)]? <;> rfl
  rw [e4, List.mem_map]
  constructor
  · rintro ⟨⟨w', d'⟩, m1, m2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj m2
    obtain ⟨m3, m4⟩ := List.mem_filter.1 m1
    have m4 : w' ∉ e.after.disk.boundary ++ e.child.boundary := by simpa using m4
    refine ⟨rfl, ?_⟩
    rcases mem_sideLabels.1 m3 with ⟨-, m5⟩ | ⟨h', -, m5⟩
    · exact .inl m5
    · obtain ⟨m6, m7⟩ := (q4 _ _ _ m5).1 m4
      refine .inr ⟨sg_inj m6, ?_⟩
      rw [m6, m7] at m5
      exact Option.some.inj (m5.symm.trans hv)
  · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
    · exact ⟨(_, 0), List.mem_filter.2 ⟨mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), by simpa using q1⟩, rfl⟩
    · exact ⟨(_, len y.primary ω c j (I j) l - (len y.primary ω c j (I j + 1) l + 1)), List.mem_filter.2 ⟨mem_sideLabels.2 (.inr ⟨_, by rw [e1]; omega, hv⟩), by simpa using hvn⟩, rfl⟩

section active
open P965 P872 P865
open P873 (IsCentral)
variable {p : PrimaryData Ω} {m : MosaicMarks} {n n' : S12.Address}

theorem sweep_face {i₀ : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i₀]? = some (.sweep n t u)) (k : Fin 2) (x : PalmSample) (P : ℝ) : chartInterface x P h m (i₀,true,(k : ℕ)) = newLabels x P h m n t u (sg k) := by
  have e1 : chartInterface x P h m (i₀,true,(k : ℕ)) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => w.freshSides z.disk.boundary
      | _, _ => [])[(k : ℕ)]?).getD [] := by rw [interface_eq x P hi]; rfl
  rw [e1, newLabels]
  cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> first | rfl | exact fresh_side _ _ _ _

/-- **The active slot before a jump** has on an interface of a passage only the number 0. -/
theorem not_active (E : Env p ω h m) (S : Set3 p ω m) {i₀ : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i₀]? = some (.sweep n t u)) {i : ℕ} {r : MosaicRequest} (hi' : (mosaicRequests h)[i]? = some r) (ha : r.address = n') (hj : r.isJump = true)
    (k : Fin 2) : ∀ᶠ j in atTop, ∀ z d, mosaicState (p.finite j ω) n' (stp p ω h m n' (.beforeJump i) j) = some z → (z.frame.active, d) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i₀,true,(k : ℕ)) → d = 0 := by
  simp only [sweep_face hi k]
  rcases P2257.active_off E S hi (sg k) hi' ha hj with ⟨rfl, hu⟩ | off
  · filter_upwards [sweep_states E hi, hu] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ hu y d hy hd
    rw [← hu] at hy
    cases h4.symm.trans hy
    rw [newLabels_eq h3 h4] at hd
    exact one_side (valid_state h1 h2 h4).2.1 _ _ _ _ (List.mem_filter.1 hd).1 (mem_sideLabels.2 (.inl ⟨rfl, rfl⟩))
  · filter_upwards [off] with j off y d hy hd
    exact absurd (List.mem_map.2 ⟨_, hd, rfl⟩) (off y hy)
end active

end CriticalFK.P2260
#print axioms CriticalFK.P2260.bridge_ev
#print axioms CriticalFK.P2260.not_active
