import CriticalFK.P1984Swap

/-! P1984: the prescribed chart fulfils `Swap`, `Keep` and `Level`. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item sl sw sR cR c_spec s_spec termDisk InSweep ringAt ringCentral slice_runs restOf)
open P1751 (NPart npMass npart FreeTerminal terminalAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {n : NPart c}

theorem alike_self (s : F14.Step) : Alike s s := by
  cases s with
  | bridge σ j => exact .inl ⟨σ, j, rfl, rfl⟩
  | face σ r => exact .inr ⟨σ, r, r, rfl, rfl, rfl⟩

theorem detached_disk {k : ℕ} (z : FiniteSample k) (d : FanCaller (ST1.representative z.1.1)) (e : PeelEvent (ST1.representative z.1.1)) :
    (detachedCaller z d e).disk = e.child := by
  unfold detachedCaller
  cases e.step with
  | face => rfl
  | bridge => dsimp only; split_ifs <;> rfl

/-- A caller which is kept whole makes no step. -/
theorem kept_stop (W : H22.Whole c P m x) (h : Kept c x b) : stopStep c x P m b = 0 := by
  by_contra h'
  exact h.2.2.1 (P1920.step_reads W (Nat.pos_of_ne_zero h'))

/-- The kept child which leaves at the step t is unique, and its disk is the child disk of the step. -/
theorem kept_child (W : H22.Whole c P m x) (hb : b ∈ callers c) (hk : Kept c x b) {t : ℕ} (ht : childStep x b = some t) {e}
    (he : (mosaicTrace x b.dropLast)[t]? = some e) : ∃ d, mosaicCaller x b = some d ∧ d.disk = e.child := by
  obtain ⟨l, d, e', q1, q2, q3, q4, q5, q6⟩ := kid_at W hb hk.1 hk.2.1
  cases ht.symm.trans q1
  cases he.symm.trans q5
  exact ⟨_, q6, detached_disk _ _ _⟩

theorem choose_child (W : H22.Whole c P m x) (hb : b ∈ callers c) (hk : Kept c x b) {t : ℕ} (ht : childStep x b = some t)
    (h : ∃ b' ∈ callers c, Kept c x b' ∧ b'.dropLast = b.dropLast ∧ childStep x b' = some t) : h.choose = b := by
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  exact (whole_half W).inj _ h1 _ hb h2.1 h2.2.1 hk.1 hk.2.1 h3 (h4.trans ht.symm)

section
variable (W : H22.Whole c P m x) (F : Fits c P m x n)
include W F

theorem step_new (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e} (he : (mosaicTrace x a)[t]? = some e) :
    Alike e.step (itemNew c P m x n a t).1 ∧ (t ∈ entered c x a → (itemNew c P m x n a t).1.child = e.step.child) ∧
      (itemNew c P m x n a t).2.1 = (itemNew c P m x n a t).1.child := by
  have G := P1921.st_of W
  rcases G.covered ha ht with ⟨i, hi⟩ | hj
  · refine ⟨?_, fun h => absurd h (G.not_entered hi), ?_⟩ <;> by_cases hr : c.sweepRetained i.val
    · rw [new_kept G hi hr, old_eq he]; exact alike_self _
    · obtain ⟨-, g2, g3, -⟩ := new_free G F hi hr he
      exact alike_of g2 g3 (good_at he).2
    · rw [new_kept G hi hr, old_eq he]; exact (good_at he).1.symm
    · exact (new_free G F hi hr he).2.2.2
  · rw [new_jump G hj, old_eq he]
    obtain ⟨g1, g2⟩ := step_ok G F he
    refine ⟨g1, fun _ => g2, ?_⟩
    change _ = (stepNew c P m x n a t e.step).child
    rw [g2, (good_at he).1]
    dsimp only
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
      generalize h.choose = b at h1 h2 h3 h4
      subst h3
      obtain ⟨d, hd, hd'⟩ := kept_child W h1 h2 h4 he
      rw [rest_size G F h1, kept_stop W h2, P1598.perim_eq (P874.requestState_zero hd)]; exact congrArg (fun D => D.filling.1) hd'
    · rfl

theorem swap_ok (hP : 1 < P) (E : P1751.Even c P n) (hb0 : 0 < palmBlue x)
    (C : ∀ κ ∈ P1923.cutoffs c, ∀ i < c.key.schema.sweeps, Clear ((actualSweep x P c.key.requests m i).map Prod.fst) (κ * palmBlue x) (4 * P ^ (3/4 : ℝ))) :
    Swap c P m x (centralNew c P m x n) (itemNew c P m x n) (restNew c P m x n) := by
  have G := P1921.st_of W
  refine ⟨(central_ok G F).1, ?_, fun a ha t ht e he => step_new W F ha ht he, fun a ha => ⟨fun d hd h0 => ?_, fun z h0 hz => ?_⟩, ?_⟩
  · obtain ⟨pair, hp⟩ := P1597.cut_exists G.adm
    rw [(central_ok G F).2, P1598.central_sum W.1 hp]
  · rw [rest_size G F ha, h0, P1598.perim_eq (P874.requestState_zero hd)]; rfl
  · rw [rest_size G F ha, P1598.perim_eq hz]
    obtain ⟨d, hd⟩ := G.caller ha
    obtain ⟨e, he⟩ := G.step_get ha (t := stopStep c x P m a - 1) (by omega)
    obtain ⟨_, _, hv, _, _, h1⟩ := step_data hd he
    rw [Nat.sub_add_cancel h0, hz] at h1
    cases h1
    exact P656.valid_perimeter hv.2.1
  · intro b hb h1 h2 f κ r hn hκ t ht e he
    exact counts_new G F hP W.2.1.1 E (C κ ⟨hκ, b, hb, f, r, hn⟩) (P1596.drop_mem hb h1 h2) ht he f

theorem level_ok (E : P1751.Even c P n) : Level c P m x (itemNew c P m x n) := by
  have G := P1921.st_of W
  intro a ha t ht s runs hs
  obtain ⟨e, he⟩ := G.step_get ha ht
  -- balanced steps of x
  have hx : (∃ s runs, e.step = .face s runs ∧ |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)) ∨ ∃ s j, e.step = .bridge s j := by
    cases hst : e.step with
    | bridge s j => exact .inr ⟨s, j, rfl⟩
    | face s r =>
      refine .inl ⟨s, r, rfl, ?_⟩
      rcases G.covered ha ht with ⟨i, hi⟩ | hj
      · exact W.2.1.1 _ (P1598.sw_mem i) e (event_mem G hi he) s r hst
      · obtain ⟨i, r', hi, h1, rfl, rfl⟩ := (G.entered_iff ha).1 hj
        obtain ⟨e', h2, h3, -⟩ := G.jump_data hi h1
        cases he.symm.trans h3
        exact W.2.1.1 _ (P1598.pc_mem hi) e (by rw [h2]; exact List.mem_singleton_self _) s r hst
  have key : ∀ s', Alike e.step s' → s'.child = e.step.child → s' = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ) := by
    rintro s' h1 h2 rfl
    rcases h1 with ⟨σ, j, -, h3⟩ | ⟨σ, r, r', h3, h4, h5⟩
    · cases h3
    · cases h4
      rcases hx with ⟨s, u, g1, g2⟩ | ⟨s, j, g1⟩
      · cases h3.symm.trans g1
        rw [h3] at h2
        have h2 : runs.sum = r.sum := h2
        rw [h2, h5]; exact g2
      · rw [h3] at g1; cases g1
  rcases G.covered ha ht with ⟨i, hi⟩ | hj
  · by_cases hr : c.sweepRetained i.val
    · rw [new_kept G hi hr, old_eq he] at hs
      exact key _ (alike_self _) rfl hs
    · exact E i _ (List.mem_of_getElem? (new_free G F hi hr he).1) _ _ hs
  · obtain ⟨g1, g2, -⟩ := step_new W F ha ht he
    exact key _ g1 (g2 hj) hs

theorem keep_ok (hP : 1 < P) (E : P1751.Even c P n)
    (C : ∀ ε ∈ jumpCutoffs c, 0 < ε → ∀ i < c.key.schema.sweeps, Clear ((actualSweep x P c.key.requests m i).map Prod.fst) (ε * P) (4 * P ^ (3/4 : ℝ))) :
    Keep c P m x (centralNew c P m x n) (itemNew c P m x n) := by
  have G := P1921.st_of W
  refine ⟨fun a ha ε hε f t ht e he => ?_, fun i r hi hr e s runs runs' he hs hs' => ?_, fun i t u hi => ?_⟩
  · refine counts_new G F hP W.2.1.1 E (C ε hε ?_) ha ht he f
    obtain ⟨r, hr, h⟩ := hε
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have hv := (G.adm.valid i r hi).2.2.2
    rw [P562.readMosaicPiece_request] at hv
    rcases h with ⟨a, rfl | rfl⟩ | ⟨a, t, u, rfl⟩ <;> exact hv.1
  · have hJ := (ring_jump hr).1
    have hj : (pc c x P m i r).first ∈ entered c x r.address := G.jump_entered ⟨i, r, hi, hJ, rfl, rfl⟩
    rw [new_jump G hj, old_eq he] at hs'
    have hs' : stepNew c P m x n r.address (pc c x P m i r).first e.step = _ := hs'
    rw [hs] at hs'
    simp only [stepNew, F14.Step.face.injEq, true_and] at hs'
    subst hs'
    obtain ⟨f1, f2⟩ := face_ok G F he hs
    have hfull : ((ringNew c P m x n (ringAt c x P m r.address (pc c x P m i r).first) runs).take ⌊(runs.length : ℝ) * (0 : ℝ)⌋₊).sum =
        (runs.take ⌊(runs.length : ℝ) * (0 : ℝ)⌋₊).sum ∧
        ((ringNew c P m x n (ringAt c x P m r.address (pc c x P m i r).first) runs).take ⌊(runs.length : ℝ) * (1 : ℝ)⌋₊).sum =
        (runs.take ⌊(runs.length : ℝ) * (1 : ℝ)⌋₊).sum := by
      refine ⟨by simp, ?_⟩
      rw [mul_one, Nat.floor_natCast, List.take_length, List.take_of_length_le f1.le, f2]
    cases r with
    | chunk a ε t u =>
      obtain ⟨j, hj1, hj2⟩ := P1598.chunk_of_piece (x := x) (P := P) (m := m) hi rfl
      have hmem : j ∈ ringAt c x P m a (pc c x P m i (.chunk a ε t u)).first :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hj2]; rfl, by rw [hj2]; rfl, by rw [hj1]⟩
      obtain ⟨e', s', r', k1, k2, T⟩ := G.face_tiles hmem
      cases he.symm.trans k1
      cases hs.symm.trans k2
      obtain ⟨-, g2, g3⟩ := (ring_ok G F T).2.2 j hmem
      obtain ⟨e₁, q1, -, -, -, -, -, q2⟩ := P1983.jump_of hi rfl (P1921.piece_desig G hi rfl)
      cases he.symm.trans q1
      rcases q2 with ⟨⟨_, _, q2⟩, -⟩ | ⟨s1, r1, q2, -, -, q3⟩
      · rw [hs] at q2; cases q2
      cases hs.symm.trans q2
      obtain ⟨o1, o2, -⟩ := q3 a ε t u rfl
      rw [hj1] at g2 g3
      rw [show (pc c x P m i (.chunk a ε t u)).outerStart = _ from o1] at g2
      rw [show (pc c x P m i (.chunk a ε t u)).outerStop = _ from o2] at g3
      exact ⟨g2, g3⟩
    | face a ε => exact hfull
    | _ => cases hr
  · obtain ⟨j, hj1, hj2⟩ := P1598.chunk_of_piece (x := x) (P := P) (m := m) hi rfl
    have hmem : j ∈ ringCentral c := Finset.mem_filter.2 ⟨Finset.mem_univ _, t, u, hj2⟩
    obtain ⟨-, g2, g3⟩ := (ring_ok G F G.central_tiles).2.2 j hmem
    rw [hj1] at g2 g3
    exact ⟨g2, g3⟩

end
end CriticalFK.P1984
