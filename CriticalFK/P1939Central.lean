import CriticalFK.P1939Slice

/-! P1939 (`P1885.Gap8`): **the two sides of a slice of the central ring** (`central_case`). The cuts are read as in `P1338.central_fat`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P1338
open P1681 (ringNum ringLen Legit Cuts Reach ringNum_chunk ringNum_central)
open P1885 (Site CEnd)
open P1801 (prts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {i k : ℕ}

theorem central_case (Z : Site p ω m c) {a b : MosaicTime} (hi : (P865.reqs c)[i]? = some (.central a b)) (hs : (i, true, k) ∈ prts c) :
    ∀ᶠ j in atTop, Goal8 p ω m c (i, true, k) j := by
  obtain ⟨h, hh0⟩ : ∃ h, h = c.key.requests := ⟨_, rfl⟩
  have Z0 := Z
  have G : Good p ω h m := hh0 ▸ Z.good
  replace hi : (mosaicRequests h)[i]? = some (.central a b) := hh0 ▸ hi
  have E := G.env
  have Z := E.set
  have hm := List.mem_of_getElem? hi
  have hh := here_root Z.ready
  have pb := palm_blue Z.ready
  have K0 := cls Z []
  have K1 := cls Z [0]
  have cut : ∀ t, t = a ∨ t = b → (∀ l, Tendsto (fun j => (rimLen (p.finite j ω) [] : ℝ) / p.scale j) atTop (𝓝 l) →
      InCut p ω h m [] l (fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊) (mosaicTime m t)) ∧
      ∀ l, Tendsto (fun j => (rimLen (p.finite j ω) [0] : ℝ) / p.scale j) atTop (𝓝 l) →
      InCut p ω h m [0] l (fun j => innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊) (mosaicTime m t) := by
    intro t ht
    have kr : KK p ω h m [0] fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) :=
      K1.congr (K1.sub ((seen_rim Z hh.2).congr (pb.mono fun j hj => hj.2.1)) (seen_red Z hm ht)) (.of_forall fun j => by ring)
    rcases central_ends Z.legal hm ht with rfl | rfl | hneu
    · exact ⟨fun l hl => InCut.zero.congr (.of_forall fun j => by simp [mosaicTime]),
        fun l hl => InCut.zero.congr (.of_forall fun j => by simp [mosaicTime, innerBefore])⟩
    · exact ⟨fun l hl => (G.full hh.1 hl).congr (pb.mono fun j hj => by simp [mosaicTime, hj.1]),
        fun l hl => (G.full hh.2 hl).congr (pb.mono fun j hj => by simp [mosaicTime, hj.2.1, hj.2.2])⟩
    · have R := Reach.root (p := p) (ω := ω) hi
      have T : ∃ r, (mosaicRequests h)[i]? = some r ∧ Cuts r ∧ t ∈ r.times := ⟨_, hi, .inl ⟨_, _, rfl⟩, by simpa [MosaicRequest.times] using ht⟩
      have e0 : ∀ t j, (ringNum (p.finite j ω) (p.scale j) h m false i t : ℤ) = ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun t j => by
        simp [ringNum, P1681.ringLen_central hi]
      have e1 : ∀ t j, (ringNum (p.finite j ω) (p.scale j) h m true i t : ℤ) =
          innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun t j => by rw [ringNum_central hi]
      constructor
      · intro l hl
        refine (G.mark (b := false) (i := i) (t := t) ⟨T, hneu, R.1⟩ (pb.mono fun j hj => ?_) hl (K0.congr (seen_blue Z hm ht) (.of_forall fun j => (e0 t j).symm))).congr
          (.of_forall fun j => e0 t j)
        rw [e0, hj.1]; simp [mosaicTime]
      · intro l hl
        refine (G.mark (b := true) (i := i) (t := t) ⟨T, hneu, R.2⟩ (pb.mono fun j hj => ?_) hl (K1.congr kr (.of_forall fun j => (e1 t j).symm))).congr
          (.of_forall fun j => e1 t j)
        rw [e1, hj.2.1]; simp [mosaicTime, hj.2.2]
  have A : ∀ᶠ j in atTop, ∃ c c', mosaicCaller (p.finite j ω) [] = some c ∧ c.fresh = true ∧ mosaicCaller (p.finite j ω) [0] = some c' ∧ c'.fresh = true ∧
      c.disk.boundary.Nodup ∧ c'.disk.boundary.Nodup ∧ c.disk.boundary.length = palmBlue (p.finite j ω) ∧ c'.disk.boundary.length = palmRed (p.finite j ω) ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ < ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmBlue (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) = (arc c.disk.boundary id ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊
        ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊).zipIdx ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc c'.disk.boundary (fun r => (palmRed (p.finite j ω) - r) % palmRed (p.finite j ω))
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)).zipIdx := by
    filter_upwards [trace_pos E (n := []) (.inl rfl), trace_pos E (n := [0]) (.inr (.inl rfl)), E.set.legal.at hi] with j ⟨c, h1, h2⟩ ⟨c', h3, h4⟩ hv
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller (p.finite j ω) [] = some c from h1)
    obtain ⟨k1, k2, k3, k4, -⟩ := central_read hi hv hp
    have q1 : mosaicCaller (p.finite j ω) [] = some (freshCaller (p.finite j ω).2.1 pair.1 true) := by unfold mosaicCaller; rw [hp]; rfl
    have q2 : mosaicCaller (p.finite j ω) [0] = some (freshCaller (p.finite j ω).2.1 pair.2 true) := by unfold mosaicCaller; rw [hp]; rfl
    cases h1.symm.trans q1; cases h3.symm.trans q2
    refine ⟨_, _, q1, rfl, q2, rfl, P656.boundary_nodup _ (disk_inj h1 h2), P656.boundary_nodup _ (disk_inj h3 h4), ?_, ?_, k1, k2, k3, k4⟩
    · rw [P656.boundary_length]; exact (P874.central_split _ hp).2.1
    · rw [P656.boundary_length]; exact (P874.central_split _ hp).2.2.1
  have hθ : mosaicTime m a < mosaicTime m b := by
    obtain ⟨j, c, c', _, _, _, _, _, _, _, _, h1, _⟩ := A.exists; exact floor_time h1
  have fr0 : Fresh p ω [] := A.mono fun j ⟨c, c', h1, h2, _⟩ => ⟨c, h1, h2⟩
  have fr1 : Fresh p ω [0] := A.mono fun j ⟨c, c', h1, h2, h3, h4, _⟩ => ⟨c', h3, h4⟩
  subst hh0
  rcases (P1801.port_shape hs).2 with hk | hk <;> dsimp only at hk <;> subst hk
  · obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready hh.1
    refine root_case Z0 (.inl ⟨rfl, rfl⟩) hh.1 fr0 hs hl hlim ((cut a (.inl rfl)).1 l hlim) ((cut b (.inr rfl)).1 l hlim) hθ ?_
    filter_upwards [A] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    rw [P1804.rim_eq h1]
    refine ⟨by omega, h11.trans ?_⟩
    congr 1
  · obtain ⟨l, hl, hlim⟩ := rim_limit G.line.ready hh.2
    refine root_case Z0 (.inr ⟨rfl, rfl⟩) hh.2 fr1 hs hl hlim ((cut a (.inl rfl)).2 l hlim) ((cut b (.inr rfl)).2 l hlim) hθ ?_
    filter_upwards [A, pb] with j ⟨c, c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hj
    have := (inner_mono (centralPanel (p.finite j ω)) h10).trans hj.2.2.le
    rw [P1804.rim_eq h3]
    refine ⟨by omega, h12.trans ?_⟩
    rw [← h8]
    congr 1

end CriticalFK.P1939
#print axioms CriticalFK.P1939.central_case
