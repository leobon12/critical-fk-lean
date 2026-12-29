import CriticalFK.P1681Split
import CriticalFK.P1681Generic
import CriticalFK.P1645Plan

/-! P1681: **`P1645.Gap8`**: readings with ring cuts are tame if those without are. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P1153 P1374 P1513 P1645

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- What is used at one sample and one choice of marks. -/
structure Site (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  ready : Ready p ω m
  slice : SliceBalance p ω
  adm : eventuallyAdmissible p ω h m
  tame : ∀ n y, Seen false (fun j => p.finite j ω) p.scale h m n y → Tame p.scale y
  free : ∀ (w : Word) (l : List (ℤ × ℕ × MosaicTime)) (E : ℤ) (i : ℕ) (lo hi : ℚ) (k : ℕ) (η : ℚ),
    (∀ a ∈ w, a.2.Avoids k) → (∀ a ∈ l, Avoids k a.2.2) → E ≠ 0 → lo < hi → 0 < η → ¬ Rel p h (ω, m) w l E i lo hi k η

theorem Site.legal (S : Site p ω h m) : P1311.Legal p ω m h := S.adm.mono fun _ hj => hj.2.1
theorem Site.separate (S : Site p ω h m) : MarksSeparate (mosaicRequests h) m := S.adm.exists.choose_spec.1.2.2

/-- Ring cuts are times in the unit interval, in rational bands. -/
theorem Site.times (S : Site p ω h m) {n} {a : Piece} (ha : Legit p ω h n a) :
    0 ≤ mosaicTime m a.2.2.2 ∧ mosaicTime m a.2.2.2 ≤ 1 ∧ ∀ lo hi k, a.2.2.2 = .mark lo hi k → lo < hi := by
  obtain ⟨⟨r, hr, hc, ht⟩, -, -⟩ := ha
  obtain ⟨j, hj⟩ := S.adm.exists
  have h1 := hj.2.2.2.2.1
  have h2 := hj.2.1 _ (P1311.piece_mem hr)
  have h3 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m a.2.2.1 r).instruction (p.scale j) m a.2.2.1 ∈
      (finiteMosaic (p.finite j ω) (p.scale j) h m).schedule := by
    refine List.mem_map.2 ⟨(_, a.2.2.1), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
    simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]
  have h4 := h1 _ h3
  have h5 := h2.2.2.2
  rw [P562.readMosaicPiece_request] at h5
  unfold MosaicPiece.instruction at h4
  rw [P562.readMosaicPiece_request] at h4
  have key : ∀ t u, a.2.2.2 ∈ [t, u] → 0 ≤ mosaicTime m t ∧ mosaicTime m t < mosaicTime m u ∧ mosaicTime m u ≤ 1 → t.Interior m → u.Interior m →
      0 ≤ mosaicTime m a.2.2.2 ∧ mosaicTime m a.2.2.2 ≤ 1 ∧ ∀ lo hi k, a.2.2.2 = .mark lo hi k → lo < hi := by
    intro t u ht h6 h7 h8
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht <;> rw [ht]
    · exact ⟨h6.1, by linarith, fun lo hi k e => by rw [e] at h7; exact h7.2.1⟩
    · exact ⟨by linarith, h6.2.2, fun lo hi k e => by rw [e] at h8; exact h8.2.1⟩
  rcases hc with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩
  · exact key t u ht h4 h5.1 h5.2.1
  · exact key t u ht h4 h5.2.1 h5.2.2.1

/-- A mark which cuts a ring cuts no clock. -/
theorem Site.clock (S : Site p ω h m) {n} {a : Piece} (ha : Legit p ω h n a) {lo hi k} (ht : a.2.2.2 = .mark lo hi k) {n' t} (hc : IsCut h n' t) :
    Avoids k t := by
  intro lo' hi' e
  subst e
  obtain ⟨⟨r, hr, hcr, htr⟩, -, -⟩ := ha
  rw [ht] at htr
  have no : ∀ {i' : ℕ} {r' : MosaicRequest}, (mosaicRequests h)[i']? = some r' → .mark lo' hi' k ∈ r'.times →
      (∃ t u, r' = .sweep n' t u) ∨ (∃ t, r' = .terminal n' t) → False := fun hr' h1 h2 => by
    have h3 := (S.separate _ _ r _ hr hr' lo hi lo' hi' k htr h1).2.2
    rcases hcr with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩ <;> rcases h2 with ⟨t', u', rfl⟩ | ⟨t', rfl⟩ <;> simp [markAxis] at h3
  cases hc with
  | sweep_first hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inl ⟨_, _, rfl⟩)
  | sweep_last hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inl ⟨_, _, rfl⟩)
  | stop hm => obtain ⟨i', hi'⟩ := List.getElem?_of_mem hm; exact no hi' (by simp [MosaicRequest.times]) (.inr ⟨_, rfl⟩)

/-- **One mark, one number** at one caller. -/
theorem Site.same (S : Site p ω h m) {n} {a a' : Piece} (ha : Legit p ω h n a) (ha' : Legit p ω h n a') {lo hi lo' hi' k}
    (ht : a.2.2.2 = .mark lo hi k) (ht' : a'.2.2.2 = .mark lo' hi' k) (j : ℕ) :
    ringNum (p.finite j ω) (p.scale j) h m a'.2.1 a'.2.2.1 a'.2.2.2 = ringNum (p.finite j ω) (p.scale j) h m a.2.1 a.2.2.1 a.2.2.2 := by
  obtain ⟨⟨r, hr, hcr, htr⟩, -, hR⟩ := ha
  obtain ⟨⟨r', hr', hcr', htr'⟩, -, hR'⟩ := ha'
  obtain ⟨e, b, i, t⟩ := a
  obtain ⟨e', b', i', t'⟩ := a'
  dsimp only at *
  subst ht ht'
  obtain ⟨rfl, rfl, hax⟩ := S.separate _ _ r r' hr hr' lo hi lo' hi' k htr htr'
  have hb : b' = b := by
    cases b <;> cases b' <;> first | rfl | skip
    · exact (Reach.not_both S.ready hr hr' hax hR hR').elim
    · exact (Reach.not_both S.ready hr' hr hax.symm hR' hR).elim
  subst hb
  exact ((ringNum_axis hr hr' hcr hax _ _).2).symm

/-- Limits of a sum of ring cuts, exact and with the marks taken out. -/
theorem Site.sum (S : Site p ω h m) {n} : ∀ l : List Piece, (∀ a ∈ l, Legit p ω h n a) → ∃ L : ℝ,
    Tendsto (fun j => (numSum (p.finite j ω) (p.scale j) h m l : ℝ) / p.scale j) atTop (𝓝 L) ∧
    Tendsto (fun j => ((l.map fun a => (a.1, a.2.2)).map fun a : ℤ × ℕ × MosaicTime =>
      (a.1 : ℝ) * mosaicTime m a.2.2 * ringLen (p.finite j ω) (p.scale j) h m a.2.1).sum / p.scale j) atTop (𝓝 L) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp [numSum], by simp⟩
  | cons a l ih =>
    intro hl
    obtain ⟨L, h1, h2⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have ha := hl a List.mem_cons_self
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha
    obtain ⟨y, -, h3, h4⟩ := ring_limits S.ready S.slice S.legal hr hc
    obtain ⟨t0, t1, -⟩ := S.times ha
    refine ⟨a.1 * (y * mosaicTime m a.2.2.2) + L, (((h4 a.2.1 a.2.2.2 t0 t1).const_mul (a.1 : ℝ)).add h1).congr fun j => ?_,
      (((h3.mul_const (mosaicTime m a.2.2.2)).const_mul (a.1 : ℝ)).add h2).congr fun j => ?_⟩
    · simp only [numSum, List.map_cons, List.sum_cons]; push_cast; ring
    · simp only [List.map_cons, List.sum_cons]; ring

theorem num_split (x : PalmSample) (P : ℝ) (Q : Piece → Prop) (l : List Piece) :
    numSum x P h m l = numSum x P h m (l.filter fun a => Q a) + numSum x P h m (l.filter fun a => ¬ Q a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [numSum, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hQ : Q a
    · simp only [hQ, decide_true, ite_true, not_true, decide_false, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]; rw [ih]; ring
    · simp only [hQ, decide_false, Bool.false_eq_true, ite_false, not_false_iff, decide_true, ite_true, List.map_cons, List.sum_cons]; rw [ih]; ring

theorem num_const (x : PalmSample) (P : ℝ) (N : ℤ) (l : List Piece) (hl : ∀ a ∈ l, (ringNum x P h m a.2.1 a.2.2.1 a.2.2.2 : ℤ) = N) :
    numSum x P h m l = (l.map fun a => a.1).sum * N := by
  induction l with
  | nil => simp [numSum]
  | cons a l ih =>
    have := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    simp only [numSum, List.map_cons, List.sum_cons] at this ⊢
    rw [this, hl a List.mem_cons_self]; ring

/-- **Remove the marks one after the other.** -/
theorem Site.all (S : Site p ω h m) {n} {w : Word} (hw : ∀ a ∈ w, Clock h a.2)
    (hs : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w)) :
    ∀ (N : ℕ) (l : List Piece), l.length ≤ N → (∀ a ∈ l, Legit p ω h n a) →
      Tame p.scale fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l := by
  have h0 := S.tame n _ hs
  have hP := S.ready.base.scale
  intro N
  induction N with
  | zero =>
    intro l hl _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simpa [numSum] using h0
  | succ N ih =>
    intro l hl hleg
    rcases l with _ | ⟨a₀, l'⟩
    · simpa [numSum] using h0
    set l := a₀ :: l' with hlst
    have hmem : a₀ ∈ l := List.mem_cons_self
    have ha₀ := hleg a₀ hmem
    obtain ⟨lo, hi, k, ht⟩ := ha₀.2.1
    let Q : Piece → Prop := fun a => ∃ lo' hi', a.2.2.2 = .mark lo' hi' k
    set T := l.filter fun a => ¬ Q a with hT
    have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
    set E : ℤ := ((l.filter fun a => Q a).map fun a => a.1).sum with hE
    have hsum : ∀ j, numSum (p.finite j ω) (p.scale j) h m l =
        E * (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) + numSum (p.finite j ω) (p.scale j) h m T := fun j => by
      rw [num_split _ _ Q l, num_const _ _ (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => Q a) fun a ha => ?_]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      exact_mod_cast S.same ha₀ (hleg a h1) ht h3 j
    by_cases hE0 : E = 0
    · have hlen : T.length ≤ N := by
        have h1 : T.length < l.length := by
          refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
          simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
          exact ⟨lo, hi, ht⟩
        omega
      have := ih T hlen hTleg
      simp only [hsum, hE0, zero_mul, zero_add]
      exact this
    obtain ⟨c0, hc0⟩ := h0.limit hP
    obtain ⟨L, hL1, hL2⟩ := S.sum T hTleg
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
    obtain ⟨y, hy, hy1, hy2⟩ := ring_limits S.ready S.slice S.legal hr hc
    obtain ⟨t0, t1, t2⟩ := S.times ha₀
    have hlim : Tendsto (fun j => ((evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (c0 + L + E * (y * mosaicTime m a₀.2.2.2))) :=
      ((hc0.add hL1).add ((hy2 a₀.2.1 a₀.2.2.2 t0 t1).const_mul (E : ℝ))).congr fun j => by rw [hsum]; push_cast; ring
    by_cases hz : c0 + L + E * (y * mosaicTime m a₀.2.2.2) = 0
    swap
    · exact .inr ⟨_, hz, hlim⟩
    exfalso
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
    refine S.free w (T.map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
    · have h1 := hw a ha
      obtain ⟨e, a⟩ := a
      cases a with
      | low n t u s => exact ⟨S.clock ha₀ ht h1.1, S.clock ha₀ ht h1.2⟩
      | _ => trivial
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have h2 := of_decide_eq_true (List.mem_filter.1 ha').2
      exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
    · rw [← hz]
      refine ((hc0.add hL2).add ((hy1.mul_const (mosaicTime m a₀.2.2.2)).const_mul (E : ℝ))).congr fun j => ?_
      rw [ht]; unfold rest; ring
    · exact (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

/-- **`P1645.Gap8`**. -/
theorem Gap8_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1645.Gap8 := by
  intro h0 Ω _ p hp hm h
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [P1644.set3_ae hT hF hp hm, hb, h0 Ω p hp hm h, generic_ae p X.finite h] with z h1 h2 h3 h4 ha n y hy
  have S : Site p z.1 h z.2 := ⟨h1.ready, h2, ha, h3 ha, h4⟩
  obtain ⟨w, l, q1, q2, q3, q4⟩ := split S.ready hy
  rcases S.all q1 q2 l.length l le_rfl q3 with ⟨d, h5⟩ | ⟨c, hc, h5⟩
  · exact .inl ⟨d, by filter_upwards [q4, h5] with j r1 r2; rw [r1, r2]⟩
  · exact .inr ⟨c, hc, h5.congr' (q4.mono fun j hj => by simp only [hj])⟩

end CriticalFK.P1681
#print axioms CriticalFK.P1681.Gap8_of
