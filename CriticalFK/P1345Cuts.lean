import CriticalFK.P1345Rings

/-! P1345: all numbers of a ring slice have bounded values: size of the ring (2), its two cuts (0 to 2), the inner size (2 or 3), the inner numbers
of the two cuts (0 to 3). -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P965 P1645 P1647 P1514
open P865 (isRing rings centrals mem_rings mem_centrals firstAt firstAt_eq outerAt innerAt adm_of pieceAt)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length}

/-- The six numbers of a slice, as sequences with values. -/
structure Six (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (N u w M I J : ℕ → ℤ) : Prop where
  size : VOn p c z δ y N 2
  lo : ∃ v : ℤ, 0 ≤ v ∧ v ≤ 2 ∧ VOn p c z δ y u v
  hi : ∃ v : ℤ, 0 ≤ v ∧ v ≤ 2 ∧ VOn p c z δ y w v
  tot : ∃ v : ℤ, (v = 2 ∨ v = 3) ∧ VOn p c z δ y M v
  ilo : ∃ v : ℤ, 0 ≤ v ∧ v ≤ 3 ∧ VOn p c z δ y I v
  ihi : ∃ v : ℤ, 0 ≤ v ∧ v ≤ 3 ∧ VOn p c z δ y J v

/-- One statement for both kinds of rings: at every late sample the slices of `ringOf` tile the ring, with panel r. -/
theorem six_of (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i0 : ℕ} {r0} (h0 : (reqs c)[i0]? = some r0) (hr0 : r0.isChunk = true)
    {N M : ℕ → ℕ} {G : ℕ → ℕ → ℕ} (g0 : ∀ᶠ j in atTop, G j 0 = 0)
    (T : ∀ᶠ j in atTop, Tiled (ringOf p c z i0) (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c)) (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c)) (N j) (begAt z.2 (reqs c)) ∧
      G j (N j) = M j ∧ ∀ i ∈ ringOf p c z i0, innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i =
        (G j (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) : ℤ) - G j (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i)) :
    Six p c z δ y (fun j => N j) (fun j => loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0) (fun j => hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0) (fun j => M j)
      (fun j => G j (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0)) (fun j => G j (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0)) := by
  have hs := ring_self (p := p) (z := z) h0 hr0
  set R := ringOf p c z i0 with hR
  set A := R.filter fun i => begAt z.2 (reqs c) i < begAt z.2 (reqs c) i0 with hA
  have hAR : A ⊆ R := Finset.filter_subset _ _
  have hni : i0 ∉ A := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hBR : insert i0 A ⊆ R := Finset.insert_subset hs hAR
  have out : ∀ᶠ j in atTop, ∀ i ∈ R, outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i =
      (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i : ℤ) - loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
    filter_upwards [T] with j ⟨h, _⟩ i hi
    exact outerAt_cut i (h.pos i hi).le
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩ := sums_val H.point hδ h0 hr0 hAR
  obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6, b7, b8⟩ := sums_val H.point hδ h0 hr0 hBR
  have total : ∀ F : ℕ → ℕ → ℤ, ∀ X : ℕ → ℕ → ℤ, (∀ᶠ j in atTop, ∀ i ∈ R, X j i =
      F j (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) - F j (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i)) → (∀ᶠ j in atTop, F j 0 = 0) →
      (∀ᶠ j in atTop, ∑ i ∈ R, X j i = F j (N j)) ∧ (∀ᶠ j in atTop, ∑ i ∈ A, X j i = F j (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0)) ∧
      ∀ᶠ j in atTop, ∑ i ∈ insert i0 A, X j i = F j (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0) := by
    intro F X h1 h2
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [T, h1, h2] with j ⟨h, _⟩ h3 h2
      rw [Finset.sum_congr rfl h3, ← h.all, h2, sub_zero]
    · filter_upwards [T, h1, h2] with j ⟨h, _⟩ h3 h2
      rw [Finset.sum_congr rfl fun i hi => h3 i (hAR hi), ← h.below hs, h2, sub_zero]
    · filter_upwards [T, h1, h2] with j ⟨h, _⟩ h3 h2
      have := h.below hs (F j)
      rw [Finset.sum_insert hni, Finset.sum_congr rfl fun i hi => h3 i (hAR hi), ← this, h2, h3 i0 hs]; ring
  obtain ⟨o1, o2, o3⟩ := total (fun _ k => k) _ out (.of_forall fun _ => rfl)
  obtain ⟨i1, i2, i3⟩ := total (fun j k => G j k) _ (T.mono fun j hj => hj.2.2) (g0.mono fun j hj => by rw [hj]; rfl)
  refine ⟨?_, ⟨a1, a2, a3, a4.congr o2⟩, ⟨b1, b2, b3, b4.congr o3⟩, ?_, ⟨a5, a6, a7, a8.congr i2⟩, ⟨b5, b6, b7, b8.congr i3⟩⟩
  · have := VOn.aff (p := p) (z := z) (δ := δ) (y := y) (Aff.outerTotal (c := c) (ringOf p c z) i0) (f := fun j => (N j : ℤ)) (by
      filter_upwards [o1] with j hj
      rw [← hj]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r, h1, h2⟩ := ring_chunk hi
      exact (outer_coord j h1 h2).symm)
    rwa [H.point.ring i0 r0 h0 hr0] at this
  · refine ⟨_, H.point.inner i0 r0 h0 hr0, VOn.aff (Aff.size (ringOf p c z) (.inner i0)) ?_⟩
    filter_upwards [i1, T] with j hj ⟨_, h, _⟩
    rw [← h, ← hj]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨r, h1, h2⟩ := ring_chunk hi
    exact (inner_coord j h1 h2).symm

theorem before_nil {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) : innerBefore r 0 = 0 := by simp [innerBefore]

/-- **The central ring.** -/
theorem central_six (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i0 : ℕ} {a b} (h0 : (reqs c)[i0]? = some (.central a b)) :
    Six p c z δ y (fun j => palmBlue (p.finite j z.1)) (fun j => ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 a⌋₊)
      (fun j => ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 b⌋₊) (fun j => palmRed (p.finite j z.1))
      (fun j => innerBefore (centralPanel (p.finite j z.1)) ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 a⌋₊)
      (fun j => innerBefore (centralPanel (p.finite j z.1)) ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 b⌋₊) := by
  have := six_of H hδ h0 rfl (N := fun j => palmBlue (p.finite j z.1)) (M := fun j => palmRed (p.finite j z.1))
    (G := fun j => innerBefore (centralPanel (p.finite j z.1))) (.of_forall fun j => before_nil _) (by
      filter_upwards [H.env.adm, P1648.central_ev H.env h0, palm_blue H.env.set.ready] with j hA ⟨pair, _, _, hp, _⟩ hb
      obtain ⟨h1, h2⟩ := central_tiled (adm_of hA) hp
      rw [central_set h0]
      exact ⟨h1, hb.2.2, h2⟩)
  have e1 : ∀ j, loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 = ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 a⌋₊ := fun j => loAt_eq h0
  have e2 : ∀ j, hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 = ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 b⌋₊ := fun j => hiAt_eq h0
  simpa only [e1, e2] using this

/-- **The ring of a designated step.** -/
theorem face_six (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i0 : ℕ} {r0} (h0 : (reqs c)[i0]? = some r0) (hr0 : isRing r0 = true) :
    ∃ N u w M I J : ℕ → ℕ, Six p c z δ y (fun j => N j) (fun j => u j) (fun j => w j) (fun j => M j) (fun j => I j) (fun j => J j) ∧
      ∀ᶠ j in atTop, ∀ x e s runs, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r0.address i0 x e → e.step = .face s runs →
        N j = runs.length ∧ u j = ⌊(runs.length : ℝ) * (cuts z.2 r0).1⌋₊ ∧ w j = ⌊(runs.length : ℝ) * (cuts z.2 r0).2⌋₊ ∧ M j = runs.sum ∧
        I j = innerBefore (facePanel (p.finite j z.1).2.1 x e) (u j) ∧ J j = innerBefore (facePanel (p.finite j z.1).2.1 x e) (w j) := by
  have hch : r0.isChunk = true := by cases r0 <;> first | rfl | cases hr0
  have hj := (P865.ring_jump hr0).1
  have G : ∀ᶠ j in atTop, ∃ q : (ℕ × ℕ) × (ℕ → ℕ), q.2 0 = 0 ∧
      Tiled (ringOf p c z i0) (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c)) (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c)) q.1.1 (begAt z.2 (reqs c)) ∧
      q.2 q.1.1 = q.1.2 ∧ (∀ i ∈ ringOf p c z i0, innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i =
        (q.2 (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) : ℤ) - q.2 (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i)) ∧
      ∀ x e s runs, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r0.address i0 x e → e.step = .face s runs →
        q.1.1 = runs.length ∧ loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 = ⌊(runs.length : ℝ) * (cuts z.2 r0).1⌋₊ ∧
        hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 = ⌊(runs.length : ℝ) * (cuts z.2 r0).2⌋₊ ∧ q.1.2 = runs.sum ∧
        q.2 = innerBefore (facePanel (p.finite j z.1).2.1 x e) := by
    filter_upwards [H.env.adm, ring_set H h0 hr0, H.env.set.legal.at h0] with j hA hR hv
    obtain ⟨d, x, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ := ring_tiled (adm_of hA) h0 hr0
    refine ⟨((runs.length, runs.sum), innerBefore (facePanel (p.finite j z.1).2.1 x e)), before_nil _, ?_, by exact_mod_cast h6, ?_, ?_⟩
    · rw [hR]; exact h5
    · rw [hR]; exact h7
    · intro x' e' s' runs' ⟨k1, k2⟩ k3
      have hb : requestStep (p.finite j z.1) (p.scale j) (reqs c) z.2 r0.address (.beforeJump i0) = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 := by
        rw [firstAt_eq h0]; simp [requestStep, (jump_first hj h0 hv).1]
      rw [hb] at k1 k2
      cases h2.symm.trans k1; cases h3.symm.trans k2; cases h4.symm.trans k3
      obtain ⟨_, _, _, _, _, _, -, _, he', hs', g1, -, -, g2, g3, -⟩ := P1343.ring_data hr0 hv
      rw [← g1, ← firstAt_eq h0] at he'
      cases h3.symm.trans he'
      cases h4.symm.trans hs'
      refine ⟨rfl, ?_, ?_, rfl, rfl⟩
      · rw [loAt_eq h0, g2]; cases r0 <;> first | rfl | cases hr0
      · rw [hiAt_eq h0, g3]; cases r0 <;> first | rfl | cases hr0
  obtain ⟨q, G2⟩ := G.choice
  have S := six_of H hδ h0 hch (N := fun j => (q j).1.1) (M := fun j => (q j).1.2) (G := fun j => (q j).2) (G2.mono fun j hj => hj.1) (G2.mono fun j hj => ⟨hj.2.1, hj.2.2.1, hj.2.2.2.1⟩)
  refine ⟨_, fun j => loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0, fun j => hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0, _,
    fun j => (q j).2 (loAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0), fun j => (q j).2 (hiAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0), S, ?_⟩
  filter_upwards [G2] with j ⟨_, _, _, _, h⟩ x e s runs h1 h2
  obtain ⟨k1, k2, k3, k4, k5⟩ := h x e s runs h1 h2
  exact ⟨k1, k2, k3, k4, by rw [k5], by rw [k5]⟩

end CriticalFK.P1345
