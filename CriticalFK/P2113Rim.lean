import CriticalFK.P2113Wrap
import CriticalFK.P1648Source

/-! P2113: positions on the rim of one caller lie between -1 and its length (`range`); one named caller has one partner; the targets of the two runs are a pair (`Duo.target`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1153 P1374 P1513

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- A window in the right order has a minimum of the order of the scale. -/
theorem low_rise (S : Pt p z h) {n t u} (hn : Here p z.1 n) (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side)
    (hle : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u) : Rises p.scale ((run p z h).low n t u s) := by
  have g := S.site.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  obtain ⟨f, x, C, e⟩ := cut_seq S hv hf hn ht
  obtain ⟨f', y, C', e'⟩ := cut_seq S hv hf hn hu
  have W : P1644.Win p z.1 a v f f' x y := ⟨C, C', by filter_upwards [hle, e, e'] with j a b c; rwa [b.1, c.1] at a⟩
  obtain ⟨b, hb, h2⟩ := P1644.mn_limit g hv (S.set3.fine a v hv) W (P1644.num s)
  refine ⟨b / 2, half_pos hb, ?_⟩
  filter_upwards [low_seq hn hf e e' s, h2.eventually (lt_mem_nhds (half_lt_self hb)), g.scale.eventually_gt_atTop 0] with j r1 r3 r4
  rw [r1]
  exact_mod_cast ((lt_div_iff₀ r4).1 r3).le

theorem side_rise (S : Pt p z h) {n} (hn : Here p z.1 n) (s : F14.Side) : Rises p.scale fun j => ((sideLen (p.finite j z.1) n 0 s : ℕ) : ℤ) := by
  obtain ⟨δ, h1, h2⟩ := low_rise S hn .start .start s (.of_forall fun _ => le_rfl)
  exact ⟨δ, h1, h2.mono fun j hj => by rw [side_low] at hj; exact hj⟩

theorem source_range (S : Pt p z h) {n} (hn : Here p z.1 n) : ∀ᶠ j in atTop, 0 ≤ sourceAt (p.finite j z.1) n ∧ sourceAt (p.finite j z.1) n < rimLen (p.finite j z.1) n := by
  obtain ⟨a, v, -, hf⟩ := follow S.site.ready.base n hn
  filter_upwards [hf, hn, rim_ev S.site.ready hn] with j q1 ⟨c, hc⟩ q2
  have hv := P964.finite_valid (q1.symm.trans hc)
  have q2 := q2.1
  rw [rimLen_eq hc] at q2 ⊢
  rw [sourceAt_eq hc]
  have := hv.2.2.resolve_right (by omega)
  omega

/-- The ends of a slice lie on its ring. -/
theorem slice_le {S : Stage} (hA : Adms S) {i r} (hi : S.req i = some r) (hj : r.isJump = true) {w e s runs} (h1 : P965.jumpAt S.x S.P S.h S.m r.address i w e) (h2 : e.step = .face s runs) (hc : r.isChunk = true) (b : Bool) :
    S.slice i b ≤ runs.length := by
  have hV := hA.2.1 _ (P1311.piece_mem hi)
  cases r with
  | face n ε => rw [face_slice hA hi h1 h2 b]; split <;> simp
  | chunk n ε t u =>
    have hV := hV.2.2.2
    rw [P562.readMosaicPiece_request] at hV
    have e2 := fun b => slice_eq hA hi rfl (fun _ _ => by simp) b
    simp only [P1681.ringNum, P1681.ringLen_chunk hi h1 h2, Bool.false_eq_true, ite_false, Nat.cast_inj] at e2
    have top : S.slice i true ≤ runs.length := by
      rw [e2]
      refine Nat.floor_le_of_le ?_
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hV.2.2.2.2.2.2.1
    cases b with
    | true => exact top
    | false =>
      refine le_trans ?_ top
      have := hV.2.2.2.2.2.2.2.1
      unfold Stage.slice; rw [piece_eq hi]; exact this.le
  | central t u => cases hj
  | _ => cases hc

theorem central_le {S : Stage} (hA : Adms S) {i t u} (hi : S.req i = some (.central t u)) (b : Bool) : S.slice i b ≤ palmBlue S.x := by
  have hV := (hA.2.1 _ (P1311.piece_mem hi)).2.2.2
  rw [P562.readMosaicPiece_request] at hV
  have h1 := hV.2.2.2.2.2.2
  unfold Stage.slice; rw [piece_eq hi]
  cases b
  · exact h1.1.le.trans h1.2
  · exact h1.2

/-- The inner bases of a slice of a jump. -/
theorem inside_le {S : Stage} (hA : Adms S) {i r n'} (hi : S.req i = some r) (hj : r.isJump = true) {w e s runs} (h1 : P965.BornAt S.x S.P S.h S.m r.address n' i w e) (h2 : e.step = .face s runs) (hc : r.isChunk = true)
    (h0 : 0 < rimLen S.x n') (b : Bool) : innerBefore (facePanel S.x.2.1 w e) (S.slice i b) ≤ runs.sum ∧ (runs.sum : ℤ) = rimLen S.x n' ∧ innerBefore (facePanel S.x.2.1 w e) runs.length = runs.sum := by
  obtain ⟨⟨hz, he⟩, c, -, hc'⟩ := id h1
  obtain ⟨k1, -, k2⟩ := (step_lengths hz he).2 s runs h2
  have h3 : (runs.sum : ℤ) = rimLen S.x n' := by rw [rimLen_eq hc', P505.detachedCaller_disk, k1]
  have h4 : innerBefore (facePanel S.x.2.1 w e) runs.length = runs.sum := face_total h2 k2 (List.length_pos_iff.2 fun h4 => by subst h4; rw [← h3] at h0; simp at h0)
  exact ⟨h4 ▸ P1648.inner_mono _ (slice_le hA hi hj h1.1 h2 hc b), h3, h4⟩

/-- **A place on the rim has a number between -1 and the length.** -/
theorem range (S : Pt p z h) {n} (hn : Here p z.1 n) (q : Spot) : ∀ᶠ j in atTop, ∀ y, Reads ((run p z h).stage j) q n .rim y → -1 ≤ y ∧ y ≤ rimLen (p.finite j z.1) n := by
  have hr0 : ∀ᶠ j in atTop, n = [] ∨ n = [0] → innerBefore (centralPanel (p.finite j z.1)) (palmBlue (p.finite j z.1)) = palmRed (p.finite j z.1) ∧ rimLen (p.finite j z.1) [0] = palmRed (p.finite j z.1) ∧
      rimLen (p.finite j z.1) [] = palmBlue (p.finite j z.1) := (palm_blue S.site.ready).mono fun j hj _ => ⟨hj.2.2, hj.2.1, hj.1⟩
  filter_upwards [S.site.adm, rim_ev S.site.ready hn, source_range S hn, hr0] with j hA h1 h2 h3 y hy
  have h0 : 0 < rimLen (p.finite j z.1) n := by have := h1.1; omega
  have hT : 0 ≤ targetAt (p.finite j z.1) n ∧ targetAt (p.finite j z.1) n < rimLen (p.finite j z.1) n := by
    rw [h1.2]; exact ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0⟩
  cases hy with
  | root _ _ => omega
  | full _ _ => change -1 ≤ rimLen (p.finite j z.1) n ∧ rimLen (p.finite j z.1) n ≤ _; omega
  | source _ => change -1 ≤ sourceAt (p.finite j z.1) n ∧ sourceAt (p.finite j z.1) n ≤ _; omega
  | target _ => change -1 ≤ targetAt (p.finite j z.1) n ∧ targetAt (p.finite j z.1) n ≤ _; omega
  | loose _ => change -1 ≤ targetAt (p.finite j z.1) n ∧ targetAt (p.finite j z.1) n ≤ _; omega
  | @blue i b t u hi =>
    have k := central_le (S := (run p z h).stage j) hA hi b
    have h3 := (h3 (.inl rfl)).2.2
    change _ ≤ palmBlue (p.finite j z.1) at k
    omega
  | @red i b t u hi =>
    have k := P1648.inner_mono (centralPanel (p.finite j z.1)) (central_le (S := (run p z h).stage j) hA hi b)
    obtain ⟨h3, h4, -⟩ := h3 (.inr rfl)
    change _ ≤ innerBefore _ (palmBlue (p.finite j z.1)) at k
    change -1 ≤ (palmRed (p.finite j z.1) : ℤ) - innerBefore (centralPanel (p.finite j z.1)) _ ∧ (palmRed (p.finite j z.1) : ℤ) - innerBefore (centralPanel (p.finite j z.1)) _ ≤ _
    omega
  | @inside a a' i b w e s runs r hi hc hm hB hs =>
    obtain ⟨r', k1, rfl, k3⟩ := hm
    cases hi.symm.trans k1
    obtain ⟨k4, k5, -⟩ := inside_le (S := (run p z h).stage j) hA hi k3 hB hs hc h0 b
    change (runs.sum : ℤ) = rimLen (p.finite j z.1) n at k5
    split <;> omega
  | @born_left a a' i w e k q y hm hB hs hq k1 k2 =>
    obtain ⟨⟨hz, he⟩, c, -, hc'⟩ := hB
    have := (step_lengths hz he).1 _ _ hs
    have hc' : mosaicCaller (p.finite j z.1) n = _ := hc'
    rw [rimLen_eq hc', P505.detachedCaller_disk, this]
    omega
  | @born_right a a' i w e k q y hm hB hs hq k1 k2 =>
    obtain ⟨⟨hz, he⟩, c, -, hc'⟩ := hB
    have := (step_lengths hz he).1 _ _ hs
    have hc' : mosaicCaller (p.finite j z.1) n = _ := hc'
    rw [rimLen_eq hc', P505.detachedCaller_disk, this]
    omega
end one

section duo
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
variable (D : Duo p z h p' z' h')
include D

theorem Duo.fun_name {n a b} (h1 : Name h h' n a) (h2 : Name h h' n b) : a = b := by
  have len : ∀ {i : ℕ} {r r' : MosaicRequest}, (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' → r'.address.length = r.address.length := fun a b => (D.form.form _ _ _ a b).2.2
  have nil : ∀ {k} {r r' : MosaicRequest}, k ≤ r.address.length → r'.address.length = r.address.length → [] = r.address.take k → r'.address.take k = [] := by
    intro k r r' k1 k2 k3
    have := congrArg List.length k3
    simp only [List.length_nil, List.length_take] at this
    exact List.eq_nil_of_length_eq_zero (by rw [List.length_take]; omega)
  rcases h1 with ⟨rfl, rfl⟩ | ⟨i, k, r, r', a1, a2, a3, a4, rfl, rfl⟩
  · rcases h2 with ⟨-, rfl⟩ | ⟨i, k, r, r', a1, a2, a3, a4, a5, rfl⟩
    · rfl
    · exact (nil a3 (len a1 a2) a5).symm
  · rcases h2 with ⟨a5, rfl⟩ | ⟨j, l, s, s', b1, b2, b3, b4, b5, rfl⟩
    · exact nil a3 (len a1 a2) a5.symm
    · exact (D.form.names i j r s r' s' a1 b1 a2 b2 k a3 l b3).2 b5

/-- The caller of a request. -/
theorem name_of {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') : Name h h' r.address r'.address :=
  .inr ⟨i, r.address.length, r, r', h1, h2, le_rfl, (D.form.form _ _ _ h1 h2).2.2.ge, by simp, by rw [← (D.form.form _ _ _ h1 h2).2.2]; simp⟩

theorem Duo.opened {n n'} (hn : Name h h' n n') {j} (H : ((run p z h).stage j).Explored n) : Opened h h' n n' := by
  obtain ⟨i, r, h1, rfl, h3⟩ := H
  obtain ⟨r', h4, h5, -⟩ := D.partner h1
  exact ⟨i, r, r', h1, h4, rfl, D.fun_name (name_of D h1 h4) hn, h3, (same_explores h5).trans h3⟩

/-- **The targets are a pair.** -/
theorem Duo.target {n n'} (hn : Name h h' n n') (hQ : ∀ j, ((run p z h).stage j).Explored n ∧ ((run p' z' h').stage j).Explored n') :
    ∃ r r', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' r r' ∧ ∀ᶠ j in atTop, targetAt (p.finite j z.1) n = r j ∧ targetAt (p'.finite j z'.1) n' = r' j := by
  obtain ⟨N1, N2⟩ := D.caller hn
  have T1 : Twin (run p z h).stage (run p' z' h').stage .target .rim n n' (fun j => targetAt (p.finite j z.1) n) fun j => targetAt (p'.finite j z'.1) n' := .of_forall fun j v w a b => by cases a; cases b; exact ⟨rfl, rfl⟩
  have T2 : Twin (run p z h).stage (run p' z' h').stage .source .rim n n' (fun j => sourceAt (p.finite j z.1) n) fun j => sourceAt (p'.finite j z'.1) n' := .of_forall fun j v w a b => by cases a; cases b; exact ⟨rfl, rfl⟩
  have H : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' (fun j => sourceAt (p.finite j z.1) n + sideLen (p.finite j z.1) n 0 .left + 1 - rimLen (p.finite j z.1) n)
      fun j => sourceAt (p'.finite j z'.1) n' + sideLen (p'.finite j z'.1) n' 0 .left + 1 - rimLen (p'.finite j z'.1) n' :=
    ((((Both.source n n').add (.low .left .start .start)).addc 1).sub (D.rims hn)).congr (.of_forall fun j => by simp only [side_low]; rfl) (.of_forall fun j => by simp only [side_low]; rfl)
  have r1 := (rim_ev D.one.site.ready N1).and (source_range D.one N1)
  have r2 := (rim_ev D.two.site.ready N2).and (source_range D.two N2)
  have red : ∀ {T S L R : ℤ} {l : ℤ}, T = (S + L + 1) % l → l = L + R + 2 → 0 ≤ S → S < l → 0 ≤ L → 0 ≤ R → T = if 0 ≤ S + L + 1 - l then S + L + 1 - l else S + L + 1 := by
    intro T S L R l h1 h2 h3 h4 h5 h6
    rw [h1]
    split_ifs
    · rw [← Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  obtain ⟨r, r', a, b⟩ := D.wrap hn H (fun _ => True)
    (r1.mono fun j ⟨⟨a, b⟩, c, d⟩ _ => by change - rimLen (p.finite j z.1) n - 1 ≤ _ ∧ _ < rimLen (p.finite j z.1) n; omega)
    (r2.mono fun j ⟨⟨a, b⟩, c, d⟩ _ => by change - rimLen (p'.finite j z'.1) n' - 1 ≤ _ ∧ _ < rimLen (p'.finite j z'.1) n'; omega) (fun hz => by
      have := D.before hn (by simp) (by simp) T1 T2 (by
        obtain ⟨δ, h1, h2⟩ := side_rise D.one N1 .right
        refine ⟨δ, h1, ?_⟩
        filter_upwards [h2, r1, hz.ge D.one.site.ready.base.scale 0] with j a ⟨⟨b1, b2⟩, b3, b4⟩ c
        have := red b2 b1 b3 b4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [ite_eq_left c] at this
        refine a.trans ?_
        exact_mod_cast (show ((sideLen (p.finite j z.1) n 0 .right : ℕ) : ℤ) ≤ sourceAt (p.finite j z.1) n - targetAt (p.finite j z.1) n by omega))
      filter_upwards [this, r2] with j a ⟨⟨b1, b2⟩, b3, b4⟩ _
      have a := a _ _ _ _ (.target (hQ j).1) (.source (hQ j).1) (.target (hQ j).2) (.source (hQ j).2)
      change targetAt (p'.finite j z'.1) n' < sourceAt (p'.finite j z'.1) n' at a
      have := red b2 b1 b3 b4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      split_ifs at this <;> omega) fun hz => by
      have := D.before hn (by simp) (by simp) T2 T1 (by
        obtain ⟨δ, h1, h2⟩ := side_rise D.one N1 .left
        refine ⟨δ, h1, ?_⟩
        filter_upwards [h2, r1, hz.ge D.one.site.ready.base.scale 1] with j a ⟨⟨b1, b2⟩, b3, b4⟩ c
        have := red b2 b1 b3 b4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [ite_eq_right (by omega)] at this
        refine a.trans ?_
        exact_mod_cast (show ((sideLen (p.finite j z.1) n 0 .left : ℕ) : ℤ) ≤ targetAt (p.finite j z.1) n - sourceAt (p.finite j z.1) n by omega))
      filter_upwards [this, r2] with j a ⟨⟨b1, b2⟩, b3, b4⟩ _
      have a := a _ _ _ _ (.source (hQ j).1) (.target (hQ j).1) (.source (hQ j).2) (.target (hQ j).2)
      change sourceAt (p'.finite j z'.1) n' < targetAt (p'.finite j z'.1) n' at a
      have := red b2 b1 b3 b4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      split_ifs at this <;> omega
  refine ⟨r, r', a, ?_⟩
  filter_upwards [b, r1, r2] with j b r1 r2
  obtain ⟨b1, b2⟩ := b trivial
  rw [← b1, ← b2, r1.1.2, r2.1.2]
  constructor <;> exact (Int.sub_emod_right _ _).symm
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.target
#print axioms CriticalFK.P2113.range
