import CriticalFK.P1514Lists
import CriticalFK.P1514Ends

/-! P1514: at a typical sample every late stage is a `Sit`, and the order of the listed steps is eventually constant. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1514
open S08 I01 P1153 P1374 P1160 P865

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

/-- What is used of a sample and of the marks. -/
structure Typ (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop where
  base : Base p ω
  good : ∀ A, Good (P1160.val (p.limit ω) A)
  quiet : Quiet (p.limit ω) m
  legal : P1311.Legal p ω m h

theorem caller_ev (H : Typ p ω m h) {n} (hn : Named (mosaicRequests h) n) :
    ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
  have root : ∀ a, mosaicCaller = mosaicCaller → (∀ x : PalmSample, mosaicCaller x a = finiteCaller x a) →
      ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c := by
    intro a _ ha
    obtain ⟨v, hv⟩ := present_all H.good a
    filter_upwards [call_ev H.base hv] with j ⟨c, hc⟩
    exact ⟨c, by rw [ha]; exact hc⟩
  rcases hn with rfl | rfl | ⟨r, hr, hnc, hu⟩
  · exact root [] rfl fun x => P874.root_names.1
  · exact root [0] rfl fun x => P874.root_names.2
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    filter_upwards [H.legal.at hi] with j hj
    obtain ⟨c, hc⟩ := caller_of hj hnc
    obtain ⟨d, hd, -⟩ := under_some hu hc
    exact ⟨d, hd⟩

/-- The primary caller behind a name. -/
theorem node_of (H : Typ p ω m h) {n} (hn : Named (mosaicRequests h) n) :
    ∃ a v, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a := follow H.base n (caller_ev H hn)

/-- A listed step is an end, before the end of the life. -/
structure Ends (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) (n a : S12.Address) (v : S12.PrimaryNode) (u : Lab)
    (f : ℕ → ℕ) (s : ℝ≥0) : Prop where
  isEnd : P1374.End p ω a v f s
  life : (s : ℝ) < (life v).toReal
  eq : ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u = f j
  jump : ((∃ i r, u = .first i ∧ (mosaicRequests h)[i]? = some r ∧ r.isJump = true) ∨ ∃ s', u = .birth s') →
    G (path v) s ≠ 0 ∧ At p ω a v f s

theorem jump_ends (H : Typ p ω m h) {n a v} (hv : (p.limit ω).tree a = .inr v) {u u' : Lab} {I : ℕ → ℕ}
    {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) (hI : At p ω a v I τ)
    (e1 : ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u = I j)
    (e2 : ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u' = I j + 1)
    (hu : ¬ ((∃ i r, u' = .first i ∧ (mosaicRequests h)[i]? = some r ∧ r.isJump = true) ∨ ∃ s', u' = .birth s')) :
    Ends p ω m h n a v u I τ ∧ Ends p ω m h n a v u' (fun j => I j + 1) τ := by
  have hl := (node_good H.good hv).last τ h0
  exact ⟨⟨.inr ⟨h0, I, 0, zero_le_one, hI, Eventually.of_forall fun j => rfl⟩, hl, e1, fun _ => ⟨h0, hI⟩⟩,
    ⟨.inr ⟨h0, I, 1, le_rfl, hI, Eventually.of_forall fun j => rfl⟩, hl, e2, fun h => (hu h).elim⟩⟩

theorem birth_ends (H : Typ p ω m h) {n a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {s : ℕ}
    (ho : Occurs (mosaicRequests h) (P873.child n s)) : ∃ I τ, Ends p ω m h n a v (.birth s) I τ ∧
      Ends p ω m h n a v (.after s) (fun j => I j + 1) τ := by
  have hc := caller_ev H (named_of_occurs ho)
  obtain ⟨j0, d0, hd0⟩ := hc.exists
  have hd1 := hd0
  rw [P873.mosaicCaller_child] at hd1
  obtain ⟨c0, -, hd1⟩ := Option.bind_eq_some_iff.mp hd1
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter hd1
  obtain ⟨κ', hκ', hsame⟩ := blue_same H.base hv hκ
  have key : ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ' f)[r]? = some (birthStep (p.finite j ω) n s) := by
    filter_upwards [hc, hsame, hf] with j ⟨d, hd⟩ h1 h2
    obtain ⟨f', κ1, r', l, e, q1, q2, -⟩ := child_data hd
    cases hdec.symm.trans q1
    rw [← h1 f, ← P1374.jumps_same h2, q2]
    simp [birthStep, hdec, q2]
  obtain ⟨I, τ, -, h0, hI, hsel⟩ := jump_selected H.base hv hκ' (f := f) (r := r)
    (key.frequently.mono fun j hj => by rw [hj]; rfl)
  have e : ∀ᶠ j in atTop, birthStep (p.finite j ω) n s = I j := by
    filter_upwards [key, hsel] with j h1 h2
    exact Option.some.inj (h1.symm.trans h2)
  exact ⟨I, τ, jump_ends H hv h0 hI e (e.mono fun j hj => by simp only [P1514.val, hj]) (by
    rintro (⟨_, _, h, -⟩ | ⟨_, h⟩) <;> cases h)⟩

/-- **Every listed step is an end.** -/
theorem lab_ends (H : Typ p ω m h) {n a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {u : Lab}
    (hu : IsLab (mosaicRequests h) n u) : ∃ f s, Ends p ω m h n a v u f s := by
  have G0 := node_good H.good hv
  have hq := H.legal.positive
  have work : ∀ {i r}, Works (mosaicRequests h) n i r → (∃ f s, Ends p ω m h n a v (.first i) f s) ∧
      ∃ f s, Ends p ω m h n a v (.last i) f s := by
    rintro i r ⟨hi, rfl, hk⟩
    have hV := H.legal.at hi
    have e1 : ∀ j, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) r.address (.first i) =
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).first := fun j => firstAt_eq hi
    have e2 : ∀ j, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) r.address (.last i) =
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).last := fun j => lastAt_eq hi
    by_cases hj : r.isJump = true
    · obtain ⟨I, τ, -, h0, hI, hd⟩ := designated_limit H.base hv hf hq (i := i)
        (hV.mono fun j hv => by rw [(jump_first hj hi hv).1]; rfl)
      have q1 : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).first = I j := by
        filter_upwards [hV, hd] with j k1 k2
        exact Option.some.inj ((jump_first hj hi k1).1.symm.trans k2)
      obtain ⟨g1, g2⟩ := jump_ends H hv (n := r.address) (u := .first i) (u' := .last i) h0 hI
        (q1.mono fun j k => (e1 j).trans k) (by
          filter_upwards [hV, q1] with j k1 k2
          rw [e2, (jump_first hj hi k1).2, k2]) (by rintro (⟨_, _, h, -⟩ | ⟨_, h⟩) <;> cases h)
      exact ⟨⟨_, _, g1⟩, _, _, g2⟩
    · have nj : ∀ {w : Lab}, (w = .first i ∨ w = .last i) →
          ¬ ((∃ i r, w = .first i ∧ (mosaicRequests h)[i]? = some r ∧ r.isJump = true) ∨ ∃ s', w = .birth s') := by
        rintro w (rfl | rfl) (⟨i', r', h1, h2, h3⟩ | ⟨_, h1⟩) <;> cases h1
        rw [hi] at h2; cases h2; exact hj h3
      have time : ∀ t, (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address t) →
          (∀ᶠ j in atTop, (mosaicState (p.finite j ω) r.address
            (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address t)).isSome) →
          ∃ f s, P1374.End p ω a v f s ∧ (s : ℝ) < (life v).toReal ∧
            ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address t = f j := by
        intro t h1 h2
        obtain ⟨f, s, k1, k2, k3⟩ := end_of H.base H.good hv hf hq H.quiet h1
        exact ⟨f, s, k1, (end_life H.base hv hf k1 (by filter_upwards [h2, k3] with j a b; rwa [← b])).lt_of_ne k2, k3⟩
      cases r with
      | sweep b t u =>
        obtain ⟨f, s, k1, k2, k3⟩ := time t (hV.mono fun j hj => hj.2.2.2.1) (hV.mono fun j hj => hj.2.1)
        obtain ⟨f', s', k1', k2', k3'⟩ := time u (hV.mono fun j hj => hj.2.2.2.2.1) (hV.mono fun j hj => hj.2.2.1)
        exact ⟨⟨f, s, k1, k2, k3.mono fun j hj => (e1 j).trans hj, fun h => (nj (.inl rfl) h).elim⟩,
          f', s', k1', k2', k3'.mono fun j hj => (e2 j).trans hj, fun h => (nj (.inr rfl) h).elim⟩
      | terminal b t =>
        obtain ⟨f, s, k1, k2, k3⟩ := time t (hV.mono fun j hj => hj.2.2.2.1) (hV.mono fun j hj => hj.2.1)
        exact ⟨⟨f, s, k1, k2, k3.mono fun j hj => (e1 j).trans hj, fun h => (nj (.inl rfl) h).elim⟩,
          f, s, k1, k2, k3.mono fun j hj => (e2 j).trans hj, fun h => (nj (.inr rfl) h).elim⟩
      | _ => rcases hk with h | h | ⟨_, h⟩ <;> first | (exact (hj h).elim) | simp [MosaicRequest.isSweep] at h
  cases u with
  | zero =>
    refine ⟨fun _ => 0, 0, .inl ⟨G_zero _, fun j => by simp⟩, ENNReal.toReal_pos G0.life_pos.ne' G0.life_top,
      Eventually.of_forall fun j => rfl, ?_⟩
    rintro (⟨_, _, h, -⟩ | ⟨_, h⟩) <;> cases h
  | first i => obtain ⟨r, hr⟩ := hu; exact (work hr).1
  | last i => obtain ⟨r, hr⟩ := hu; exact (work hr).2
  | birth s => obtain ⟨I, τ, h1, -⟩ := birth_ends H hv hf hu; exact ⟨_, _, h1⟩
  | after s => obtain ⟨I, τ, -, h1⟩ := birth_ends H hv hf hu; exact ⟨_, _, h1⟩

end CriticalFK.P1514
