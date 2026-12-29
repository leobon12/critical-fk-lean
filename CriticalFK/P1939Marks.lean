import CriticalFK.P1939Ends
import CriticalFK.P1935
import CriticalFK.P1939Pair
import CriticalFK.P1338Outer

/-! P1939 (`P1885.Gap8`), **the outer side of a slice**: a height next to a neutral mark is far from all readings (`near_mark`); the labels of the slice and their heights in one sample (`outer_at`, `outer_span`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P965 P1645 P1647 P1648 P1338 P1938
open P1649 (On IsA IsT Bd Rim Alive Dep)
open P1884 (Smp Op jump_U)
open P1885 (Site)
open P865 (isRing ring_jump)
open P1514 (cuts)
open P1681 (ringNum ringLen Legit Cuts Reach evalW Word Atom Clock)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n : S12.Address} {i k : ℕ} {r : MosaicRequest} {s : F14.Side}

/-- The side length after the ring. -/
def ln (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (i : ℕ) (s : F14.Side) (j : ℕ) : ℤ :=
  P965.sideLen (p.finite j ω) n (stp p ω c.key.requests m n (.afterJump i) j) s

/-- **Next to a neutral mark** a height is far from all readings. -/
theorem near_mark (Z : Site p ω m c) (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true)
    (hs : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e → ∃ runs, e.step = .face s runs)
    {t : MosaicTime} (ht : t = (ringTimes r).1 ∨ t = (ringTimes r).2) (hneu : Neutral t) (κ : ℤ) :
    KK p ω c.key.requests m r.address (fun j => ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) ∧
    Near p ω m c r.address s none (fun j => ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) ∧
    ∀ᶠ j in atTop, ∀ z e runs, jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e → e.step = .face s runs →
      ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ := by
  have G := Z.good
  have E := G.env
  have S := E.set
  have hj := (ring_jump hr).1
  have K := cls S r.address
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut c.key.requests r.address (.afterJump i) := .after hi rfl hj
  have cb : IsCut c.key.requests r.address (.beforeJump i) := .before hi rfl hj
  have hRC : RingCut c.key.requests i r.address t := by rcases ht with rfl | rfl; exacts [c1, c2]
  have hn : Here p ω r.address := (trace_pos E (jump_named E hi hj)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have A : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e ∧ e.step = .face s runs ∧ N = runs.length ∧
      ln p ω m c r.address i s j + 2 = P965.sideLen (p.finite j ω) r.address (stp p ω c.key.requests m r.address (.beforeJump i) j) s + N := by
    filter_upwards [ring_state E hi hr, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    refine ⟨runs.length, z, e, runs, h3, h7, rfl, ?_⟩
    unfold ln
    rw [sideLen_eq h5, sideLen_eq h3.1]; omega
  obtain ⟨N, A⟩ := A.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length :=
    A.mono fun j ⟨z, e, runs, h3, h5, h6, _⟩ => ⟨z, e, runs, h3, h5, h6⟩
  have kl : KK p ω c.key.requests m r.address (ln p ω m c r.address i s) := seen_len ca s
  have kN : KK p ω c.key.requests m r.address fun j => (N j : ℤ) := by
    refine K.congr (K.addc (K.sub kl (seen_len cb s)) 2) ?_
    filter_upwards [A] with j ⟨z, e, runs, _, _, _, h1⟩
    omega
  have kt : KK p ω c.key.requests m r.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) :=
    K.congr (K.sub (K.add (seen_len cb s) kN) (seen_slice S hRC hNj)) (.of_forall fun j => by simp only [lowAt]; rw [low_self]; ring)
  obtain ⟨hl, e1⟩ : Legit p ω c.key.requests r.address (1, false, i, t) ∧ ∀ᶠ j in atTop, ∀ z e runs, jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e → e.step = .face s runs →
      ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ := by
    rcases ring_ends S.legal hRC with rfl | rfl | ⟨ε, a, b, hr', ht', -⟩
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    · obtain ⟨_, _, _, h⟩ := hneu; cases h
    · refine ⟨⟨⟨_, hr', .inr ⟨_, _, _, _, rfl⟩, by simpa [MosaicRequest.times] using ht'⟩, hneu, Reach.outside G.line.ready hr' hn⟩, ?_⟩
      refine .of_forall fun j z e runs h1 h2 => ?_
      simp only [ringNum, P1681.ringLen_chunk hr' h1 h2, Bool.false_eq_true, ite_false]
  have e2 : ∀ᶠ j in atTop, (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) = ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t := by
    filter_upwards [hNj, e1] with j ⟨z, e, runs, h1, h2, h3⟩ h4
    rw [h4 z e runs h1 h2, h3]
  have ky : KK p ω c.key.requests m r.address (fun j => ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) :=
    K.sub (K.addc kl κ) (K.congr kt e2)
  refine ⟨ky, fun R hR => ?_, e1⟩
  have el : ∀ j, (lowAt (fun j => p.finite j ω) p.scale c.key.requests m r.address (.afterJump i) (.afterJump i) s j) = ln p ω m c r.address i s j := fun j => by
    simp only [lowAt, ln]; rw [low_self]
  have kR : KK p ω c.key.requests m r.address R := by
    rcases hR with hR | rfl
    · exact hR.kk
    · exact .const _ 0
  have H : Sp (fun j => ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) R ∧
      ¬ Fixed fun j => (ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) - R j := by
    have hF : ¬ Fixed fun j => (ln p ω m c r.address i s j + κ - ringNum (p.finite j ω) (p.scale j) c.key.requests m false i t) - R j := by
      intro hx
      rcases hR with ⟨t1, u1, ht1, hu1, h3⟩ | rfl
      · have ew : ∀ j, evalW (p.finite j ω) (p.scale j) c.key.requests m [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (κ, .one), (-1, .low r.address t1 u1 s)] =
            ln p ω m c r.address i s j + κ - lowAt (fun j => p.finite j ω) p.scale c.key.requests m r.address t1 u1 s j := fun j => by
          rw [← el]; simp [evalW, Atom.num, lowAt]; ring
        refine G.no_ring (n := r.address) (w := [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (κ, .one), (-1, .low r.address t1 u1 s)])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl | rfl); exacts [⟨ca, ca⟩, trivial, ⟨ht1, hu1⟩]) ?_ hl ?_
        · simp only [ew]
          exact (Seen.addc ((Seen.low (s := s) ca ca).congr (.of_forall el)) κ).sub (.low ht1 hu1)
        · obtain ⟨d, hd⟩ := hx
          exact ⟨d, by filter_upwards [hd, h3] with j a1 a2; rw [ew, ← a1, a2]; ring⟩
      · have ew : ∀ j, evalW (p.finite j ω) (p.scale j) c.key.requests m [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (κ, .one)] = ln p ω m c r.address i s j + κ := fun j => by
          rw [← el]; simp [evalW, Atom.num, lowAt]
        refine G.no_ring (n := r.address) (w := [(1, Atom.low r.address (.afterJump i) (.afterJump i) s), (κ, .one)])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl); exacts [⟨ca, ca⟩, trivial]) ?_ hl ?_
        · simp only [ew]
          exact (Seen.addc ((Seen.low (s := s) ca ca).congr (.of_forall el)) κ)
        · obtain ⟨d, hd⟩ := hx
          exact ⟨d, by filter_upwards [hd] with j a1; rw [ew, ← a1]; ring⟩
    exact ⟨sp_of_sharp (G.sharp (n := r.address) (.sub ky kR)) fun hx => (hF hx).elim, hF⟩
  rcases H.1.cases with h | h | h
  · exact (H.2 ⟨0, h.mono fun j hj => by dsimp only at hj ⊢; omega⟩).elim
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

/-! ### One sample -/

/-- **A label of the outer side**: it is new, and its position gives the distance from the active slot. -/
theorem outer_at (A : Smp c) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) {v δ : ℕ} (hv : (v, δ) ∈ A.I (i, true, 0)) {z e runs}
    (hz : jumpAt A.x A.P c.key.requests A.m r.address i z e) (hs : e.step = .face s runs) :
    ¬ Bd A.x r.address (A.T i) v ∧ ∀ D : ℕ, 1 ≤ D →
      (D : ℤ) = (if s = .left then (⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ : ℤ) + δ - 1 else ⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊ - 1 - δ) →
      ∃ g : ℕ, On A.x r.address (A.U i) s g v ∧ (g : ℤ) = P965.sideLen A.x r.address (A.U i) s - D := by
  have hop : Op c r.address i r := ⟨hi, rfl, .inr (ring_jump hr).1⟩
  have hU := jump_U A hop (ring_jump hr).1
  have hT := (P1935.jump_cut hi rfl (ring_jump hr).1 A).1
  obtain ⟨H, z', e', s', runs', k1, k2, k3, k4, k5, k6, k7, k8⟩ := P1793.outer_dep hi hr (A.valid hi) hv
  have he : (mosaicTrace A.x r.address)[A.T i]? = some e := by rw [hT]; exact hz.2
  cases he.symm.trans k2
  cases hs.symm.trans k4
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr (A.valid hi) (by rw [← P865.firstAt_eq hi]; exact he) hs
  have k8 : Dep A.x r.address (A.T i + 1) s (if s = .left then P1804.st A.x A.P A.m (P865.reqs c) i + δ - 1 else P1804.sp A.x A.P A.m (P865.reqs c) i - 1 - δ) v := k8
  rw [P1804.st_eq hi, P1804.sp_eq hi, o1, o2, ← hU] at k8
  refine ⟨fun ⟨w, h1, h2⟩ => k5 (by cases k1.symm.trans h1; exact h2), fun D hD hD' => ?_⟩
  rw [← hD'] at k8
  rcases k8 with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨g, h1, h2⟩
  · omega
  · exact (k7 (by rw [hU] at h1; exact h1)).elim
  · exact ⟨g, h2, h1⟩

/-- **The positions on the outer side.** -/
theorem outer_span (A : Smp c) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) {z e runs} (hz : jumpAt A.x A.P c.key.requests A.m r.address i z e) (hs : e.step = .face s runs)
    (h2 : 2 ≤ runs.length) :
    Span A (i, true, 0) (if (if s = .left then ⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ else runs.length - ⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊) = 0 then 1 else 0)
      (⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ - 1) := by
  have hv := A.valid hi
  obtain ⟨⟨c0, hc⟩, h0⟩ := P1793.alive_step hz.2
  obtain ⟨z', hz', hpe, -, -, hw⟩ := P872.step_data hc hz.2
  cases hz.1.symm.trans hz'
  obtain ⟨q1, q2, -, -, q5, q6⟩ := outer_one hi hr hv hc h0 hz hs h2 (valid_state hc h0 hw) hpe
  obtain ⟨_, _, _, _, l1, -, l3, l4, -⟩ := face_read hi hr hv
  cases hz.1.symm.trans l1.1; cases hz.2.symm.trans l1.2; cases hs.symm.trans l3
  intro d
  have key : (∃ v, (v, d) ∈ A.I (i, true, 0)) ↔ ∃ k, Rel e.after.disk.boundary (chartInterface A.x A.P c.key.requests A.m (i, true, 0)) k d := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨q, hq⟩ := List.getElem?_of_mem (q6 v (List.mem_map_of_mem (f := Prod.fst) hv)).1
      exact ⟨q, q, v, d, rfl, rfl, hq, hv⟩
    · rintro ⟨k, q, v, d', -, h4, -, h5⟩
      obtain rfl : d' = d := by exact_mod_cast h4
      exact ⟨v, h5⟩
  rw [key]
  simp only [q5]
  unfold low0
  generalize (if s = .left then ⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ else runs.length - ⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊) = q
  constructor
  · rintro ⟨k, h3, h4, h5⟩
    split_ifs <;> omega
  · rintro ⟨h3, h4⟩
    refine ⟨(d : ℤ) - 1 + q, ?_⟩
    split_ifs at h3 <;> omega

end CriticalFK.P1939
#print axioms CriticalFK.P1939.near_mark
#print axioms CriticalFK.P1939.outer_span
