import CriticalFK.P909Plan
import CriticalFK.P908

/-! P1229: two fans of a `Master` with close start windows read the same on almost every noise; then nearness of a finite fan passes from one to the other. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1229
open S48 S07 P658 P660 P908 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- All readouts of `ChildNear` up to depth `d` with labels and entries below `N` agree (the ends of the windows may differ). -/
def Alike (Φ Ψ : FanSpace T Z) (d N : ℕ) (z : Z) : Prop :=
  Φ.start.isNone = Ψ.start.isNone ∧ ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, i < N) → Φ.node z a = Ψ.node z a ∧
    (Φ.rim z a).birth = (Ψ.rim z a).birth ∧ ((Φ.rim z a).origin, (Φ.rim z a).rate) = ((Ψ.rim z a).origin, (Ψ.rim z a).rate) ∧
    ∀ j < N, Φ.marks z (Φ.rim z a).birth (j + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ↔
      Ψ.marks z (Ψ.rim z a).birth (j + 1) ∈ Ioo (Ψ.rim z a).lo (Ψ.rim z a).hi

theorem Alike.symm {Φ Ψ : FanSpace T Z} {d N z} (h : Alike Φ Ψ d N z) : Alike Ψ Φ d N z :=
  ⟨h.1.symm, fun a h1 h2 => ⟨(h.2 a h1 h2).1.symm, (h.2 a h1 h2).2.1.symm, (h.2 a h1 h2).2.2.1.symm,
    fun j hj => ((h.2 a h1 h2).2.2.2 j hj).symm⟩⟩

theorem sizeFrom_congr {Φ Ψ : FanSpace T Z} {z : Z} : ∀ (a b : List ℕ),
    (∀ c, c <+: a → Φ.node z (b ++ c) = Ψ.node z (b ++ c)) → Φ.sizeFrom z b a = Ψ.sizeFrom z b a
  | [], _, _ => rfl
  | i :: a, b, h => by
    have h0 : Φ.path z b = Ψ.path z b := by
      have := h [] List.nil_prefix
      rw [List.append_nil] at this
      exact congrArg T.path this
    unfold FanSpace.sizeFrom
    rw [h0, sizeFrom_congr a (b ++ [i]) fun c hc => by simpa using h (i :: c) (by simpa using hc)]

theorem rimFrom_congr {p p' : List ℕ → CornerPath} : ∀ (a b : List ℕ) (R : Rim),
    (∀ c, c <+: a → p (b ++ c) = p' (b ++ c)) → rimFrom p b R a = rimFrom p' b R a
  | [], _, _, _ => rfl
  | i :: a, b, R, h => by
    have h0 : p b = p' b := by simpa using h [] List.nil_prefix
    unfold rimFrom
    rw [h0]
    exact rimFrom_congr a _ _ fun c hc => by simpa using h (i :: c) (by simpa using hc)

/-- **Transfer.** Nearness to `Φ` with the error `ε'` is nearness to `Ψ` with the error `ε`. -/
theorem Alike.near {Φ Ψ : FanSpace T Z} {d N : ℕ} {z : Z} (h : Alike Φ Ψ d N z) (hm : Φ.marks = Ψ.marks) {ε' ε : ℝ} (h0 : 0 < ε')
    (hε : ε' ≤ ε) (hN : 1 / ε ≤ N) {w : Window} {x : FanInput} (hx : ChildNear Φ w d ε' x z) : ChildNear Ψ w d ε x z := by
  obtain ⟨J, hJ, hc⟩ := hx
  have hinv : 1 / ε ≤ 1 / ε' := one_div_le_one_div_of_le h0 hε
  have hlt : ∀ j : ℕ, (j : ℝ) < 1 / ε → j < N := fun j hj => by exact_mod_cast hj.trans_le hN
  refine ⟨J, hJ, fun a ha hl => ?_⟩
  obtain ⟨c, h1, ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, h3⟩ := hc a ha fun i hi => (hl i hi).trans_le hinv
  have hpre : ∀ b, b <+: a → Φ.node z b = Ψ.node z b := fun b hb =>
    (h.2 b (hb.length_le.trans ha) fun i hi => hlt i (hl i (hb.subset hi))).1
  have hpath : ∀ b, b <+: a → Φ.path z b = Ψ.path z b := fun b hb => congrArg T.path (hpre b hb)
  have hsize : Φ.size z a = Ψ.size z a := sizeFrom_congr a [] fun c hc => by simpa using hpre c hc
  obtain ⟨-, r1, r2, r3⟩ := h.2 a ha fun i hi => hlt i (hl i hi)
  obtain ⟨r4, r5⟩ := Prod.ext_iff.1 r2
  dsimp only at r4 r5
  have hnone : Φ.start = none ↔ Ψ.start = none := by rw [← Option.isNone_iff_eq_none, h.1, Option.isNone_iff_eq_none]
  have hfresh : Φ.Fresh z a ↔ Ψ.Fresh z a := by unfold FanSpace.Fresh; rw [r1, hnone]
  have hpos : Φ.positive z a = Ψ.positive z a := by
    unfold FanSpace.positive; rw [h.1, hpath _ (List.dropLast_prefix a)]
  have hright : Φ.rightward z a = Ψ.rightward z a := by
    unfold FanSpace.rightward; rw [hpath _ (List.dropLast_prefix a)]
  have hentry : ∀ j, entryAt Φ z a j = entryAt Ψ z a j := fun j => by unfold entryAt; rw [r1, hm]
  have hplace : ∀ j, placeAt Φ z a j = placeAt Ψ z a j := fun j => by
    unfold placeAt Rim.own
    rw [hentry, r4, r5, hm]
    simp only [hfresh]
  obtain ⟨-, -, -, s3⟩ := h.2 [] (Nat.zero_le _) (by simp)
  have hstart : ∀ Θ : FanSpace T Z, Θ.rim z [] = startRim Θ.start := fun _ => rfl
  have hb : ∀ Θ : FanSpace T Z, (startRim Θ.start).birth = [] := fun Θ => by cases Θ.start <;> rfl
  rw [hstart, hstart, hb, hb] at s3
  refine ⟨c, h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hsize]; exact n1.trans_le hε
  · rw [n2]; exact decide_eq_decide.2 hfresh
  · rw [n3, hpos]
  · intro h; rw [n4 h, hright]
  · rw [← hm]; exact n5.trans_le hε
  · intro j hj; rw [← hm, ← r1]; exact (n6 j (hj.trans_le hinv)).trans_le hε
  · intro j hj hst
    obtain ⟨t, t1, t2⟩ := n7 j (hj.trans_le hinv) fun hb' => by
      have := hst (r1 ▸ hb')
      unfold entryAt at this ⊢
      rw [← r1, hb'] at this
      rw [hb']
      exact (s3 j (hlt j hj)).2 this
    refine ⟨t, t1, ?_⟩
    have e : entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi ↔ entryAt Ψ z a j ∈ Ioo (Ψ.rim z a).lo (Ψ.rim z a).hi := r3 j (hlt j hj)
    by_cases hc : entryAt Ψ z a j ∈ Ioo (Ψ.rim z a).lo (Ψ.rim z a).hi
    · rw [ite_eq_left (e.2 hc)] at t2
      rw [ite_eq_left hc, ← hplace]
      exact ⟨t2.1, t2.2.trans_le hε⟩
    · rw [ite_eq_right fun h => hc (e.1 h)] at t2
      rw [ite_eq_right hc]; exact t2
  · intro hd; rw [← hpath a List.prefix_rfl]; exact pathNearLate_mono hε (n8 hd)
  · rw [← hsize, ← hpre a List.prefix_rfl]; exact h3.trans_le hε

/-- Finitely many addresses. -/
theorem finite_addr (d N : ℕ) : {a : List ℕ | a.length ≤ d ∧ ∀ i ∈ a, i < N}.Finite := by
  refine ((List.finite_length_le (Fin N) d).image (List.map Fin.val)).subset fun a ha => ?_
  refine ⟨a.pmap (fun i hi => (⟨i, hi⟩ : Fin N)) ha.2, by simpa using ha.1, ?_⟩
  rw [List.map_pmap]; simp

/-- Measurable form of the rim of a fan. -/
def rimOf (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : Coord := rimM (Φ.path z) [] (toCoord (startRim Φ.start)) a

theorem measurable_rimOf {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Measurable (rimOf Φ a) :=
  (measurable_rimM a []).comp (measurable_const.prodMk (Measurable.of_eval fun b => h.1.2.2.1.comp (h.2.2.2.2.1 b)))

theorem meas_all {ι : Sort*} [Countable ι] {p : ι → Z → Prop} (h : ∀ i, MeasurableSet {z | p i z}) : MeasurableSet {z | ∀ i, p i z} := by
  have e : {z | ∀ i, p i z} = ⋂ i, {z | p i z} := by ext z; simp
  rw [e]; exact .iInter h

/-- `Alike` is an event up to a null set. -/
theorem alike_null [StandardBorelSpace Ω] {Φ Ψ : FanSpace T Z} (h : IsFan Φ) (h' : IsFan Ψ) (hl : Ψ.law = Φ.law) (d N : ℕ) :
    NullMeasurableSet {z | Alike Φ Ψ d N z} Φ.law := by
  have h1 := (typical_ae h).mono fun z hz => hz.2.1
  have h2 := (typical_ae h').mono fun z hz => hz.2.1
  rw [hl] at h2
  let S : Set Z := {z | Φ.start.isNone = Ψ.start.isNone ∧ ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, i < N) → Φ.node z a = Ψ.node z a ∧
    (rimOf Φ a z).1 = (rimOf Ψ a z).1 ∧ (rimOf Φ a z).2.2.2 = (rimOf Ψ a z).2.2.2 ∧
    ∀ j < N, Elig (rimOf Φ a z) (Φ.marks z) j ↔ Elig (rimOf Ψ a z) (Ψ.marks z) j}
  have hE : ∀ {Θ : FanSpace T Z}, IsFan Θ → ∀ a j, MeasurableSet {z | Elig (rimOf Θ a z) (Θ.marks z) j} := fun {Θ} hΘ a j => by
    have r := measurable_rimOf hΘ a
    have e : Measurable fun z => Θ.marks z (rimOf Θ a z).1 (j + 1) :=
      measurable_entry.comp ((hΘ.2.2.2.2.2.1.prodMk r.fst).prodMk measurable_const)
    exact (measurableSet_lt r.snd.fst e).inter (measurableSet_lt e r.snd.snd.fst)
  have hS : MeasurableSet S := by
    refine (MeasurableSet.const _).inter ?_
    refine meas_all fun a => meas_all fun _ => meas_all fun _ => ?_
    refine (measurableSet_eq_fun (h.2.2.2.2.1 a) (h'.2.2.2.2.1 a)).inter ((measurableSet_eq_fun (measurable_rimOf h a).fst
      (measurable_rimOf h' a).fst).inter ((measurableSet_eq_fun (measurable_rimOf h a).snd.snd.snd
      (measurable_rimOf h' a).snd.snd.snd).inter ?_))
    exact meas_all fun j => meas_all fun _ => (hE h a j).iff (hE h' a j)
  refine hS.nullMeasurableSet.congr ?_
  filter_upwards [h1, h2] with z g1 g2
  have e1 : ∀ a, rimOf Φ a z = toCoord (Φ.rim z a) := fun a => rimM_eq g1 a [] _
  have e2 : ∀ a, rimOf Ψ a z = toCoord (Ψ.rim z a) := fun a => rimM_eq g2 a [] _
  refine propext ?_
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [e1, e2]
  rfl

theorem near_starts {s : P909.Start} {t : ℕ → P909.Start} (h : ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart s) (toStart (t n))) :
    Near (startRim (toStart s)) fun n => startRim (toStart (t n)) := by
  cases hs : toStart s with
  | none =>
    refine Near.congr (near_const _) ?_
    filter_upwards [h 1 one_pos] with n hn
    rw [hs] at hn
    cases ht : toStart (t n) with
    | none => rfl
    | some q => rw [ht] at hn; exact hn.elim
  | some p =>
    have key : ∀ δ > 0, ∀ᶠ n in atTop, ∃ q, toStart (t n) = some q ∧ |p.1 - q.1| < δ ∧ |p.2 - q.2| < δ := fun δ hδ => by
      filter_upwards [h δ hδ] with n hn
      rw [hs] at hn
      cases ht : toStart (t n) with
      | none => rw [ht] at hn; exact hn.elim
      | some q => rw [ht] at hn; exact ⟨q, rfl, hn⟩
    refine ⟨?_, Metric.tendsto_nhds.2 fun δ hδ => ?_, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
    · filter_upwards [key 1 one_pos] with n ⟨q, hq, _⟩
      rw [hq]; exact ⟨rfl, rfl, rfl⟩
    · filter_upwards [key δ hδ] with n ⟨q, hq, h1, _⟩
      rw [hq, dist_comm, Real.dist_eq]; exact h1
    · filter_upwards [key δ hδ] with n ⟨q, hq, _, h1⟩
      rw [hq, dist_comm, Real.dist_eq]; exact h1

/-- No entry changes its place with respect to the window in the limit. -/
theorem elig_eventually {v : List ℕ → CornerPath} {m : P909.Marks} {R0 : Rim} {Rs : ℕ → Rim} (h : Typical v m R0) (h0 : R0.birth = [])
    (hr : 0 < R0.rate) (hn : Near R0 Rs) (a : List ℕ) (j : ℕ) :
    ∀ᶠ n in atTop, P908.list m (rimFrom v [] R0 a) j ∈ Ioo (rimFrom v [] R0 a).lo (rimFrom v [] R0 a).hi ↔
      P908.list m (rimFrom v [] R0 a) j ∈ Ioo (rimFrom v [] (Rs n) a).lo (rimFrom v [] (Rs n) a).hi := by
  obtain ⟨-, h2, h3⟩ := stable h h0 hr hn a
  by_cases hc : ∃ c, c <+: a ∧ c ≠ a ∧ (rimFrom v [] R0 c).birth = (rimFrom v [] R0 a).birth ∧
      firstIndex (rimFrom v [] R0 c) (P908.list m (rimFrom v [] R0 c)) = j
  · obtain ⟨c, c1, c2, c3, c4⟩ := hc
    have g1 := h3 c c1 c2 c3
    obtain ⟨n0, g2⟩ := ((stable h h0 hr (near_const R0) a).2.2 c c1 c2 c3).exists
    rw [c4] at g1 g2
    filter_upwards [g1] with n hn using iff_of_false g2 hn
  · have hE := h.ends a j fun c c1 c2 c3 c4 => hc ⟨c, c1, c2, c3, c4⟩
    have e1 : ∀ᶠ n in atTop, ((rimFrom v [] R0 a).lo < P908.list m (rimFrom v [] R0 a) j ↔
        (rimFrom v [] (Rs n) a).lo < P908.list m (rimFrom v [] R0 a) j) := by
      rcases lt_or_gt_of_ne hE.1 with h4 | h4
      · filter_upwards [h2.lo.eventually_const_lt h4] with n hn using iff_of_false h4.not_gt hn.not_gt
      · filter_upwards [h2.lo.eventually_lt_const h4] with n hn using iff_of_true h4 hn
    have e2 : ∀ᶠ n in atTop, (P908.list m (rimFrom v [] R0 a) j < (rimFrom v [] R0 a).hi ↔
        P908.list m (rimFrom v [] R0 a) j < (rimFrom v [] (Rs n) a).hi) := by
      rcases lt_or_gt_of_ne hE.2 with h4 | h4
      · filter_upwards [h2.hi.eventually_const_lt h4] with n hn using iff_of_true h4 hn
      · filter_upwards [h2.hi.eventually_lt_const h4] with n hn using iff_of_false h4.not_gt hn.not_gt
    filter_upwards [e1, e2] with n g1 g2 using and_congr g1 g2

/-- **Convergent starts read the same.** -/
theorem alike_eventually {M : Master T} (hM : M.Good) {s : P909.Start} {t : ℕ → P909.Start} (hs : Valid s) (ht : ∀ n, Valid (t n))
    (h : ∀ δ > 0, ∀ᶠ n in atTop, StartClose δ (toStart s) (toStart (t n))) :
    ∀ᵐ ν ∂M.law, ∀ d N, ∀ᶠ n in atTop, Alike (M.fan s) (M.fan (t n)) d N ν := by
  have hnear := near_starts h
  have h0 : (startRim (toStart s)).birth = [] ∧ 0 < (startRim (toStart s)).rate := by cases toStart s <;> simp [startRim, Rim.whole]
  filter_upwards [typical_ae (hM.2.2.2.1 s hs), hM.2.2.2.2 s t hs ht h] with ν g1 g2 d N
  have k1 : ∀ᶠ n in atTop, (toStart s).isNone = (toStart (t n)).isNone := by
    filter_upwards [h 1 one_pos] with n hn
    cases h1 : toStart s <;> cases h2 : toStart (t n) <;> rw [h1, h2] at hn <;> first | rfl | exact hn.elim
  have k2 : ∀ᶠ n in atTop, ∀ a ∈ {a : List ℕ | a.length ≤ d ∧ ∀ i ∈ a, i < N}, M.node (t n) ν a = M.node s ν a :=
    (Filter.eventually_all_finite (finite_addr d N)).2 fun a _ => g2 a
  have k3 : ∀ᶠ n in atTop, ∀ a ∈ {a : List ℕ | a.length ≤ d ∧ ∀ i ∈ a, i < N},
      ((rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a).birth = ((M.fan s).rim ν a).birth ∧
        (rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a).origin = ((M.fan s).rim ν a).origin ∧
        (rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a).rate = ((M.fan s).rim ν a).rate) ∧
      ∀ j ∈ Finset.range N, P908.list (M.marks ν) ((M.fan s).rim ν a) j ∈ Ioo ((M.fan s).rim ν a).lo ((M.fan s).rim ν a).hi ↔
        P908.list (M.marks ν) ((M.fan s).rim ν a) j ∈ Ioo (rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a).lo
          (rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a).hi :=
    (Filter.eventually_all_finite (finite_addr d N)).2 fun a _ => (stable g1.1 h0.1 h0.2 hnear a).2.1.same.and
      ((Filter.eventually_all_finset _).2 fun j _ => elig_eventually g1.1 h0.1 h0.2 hnear a j)
  filter_upwards [k1, k2, k3] with n q1 q2 q3
  refine ⟨q1, fun a ha hl => ?_⟩
  have hr : (M.fan (t n)).rim ν a = rimFrom ((M.fan s).path ν) [] (startRim (toStart (t n))) a :=
    rimFrom_congr a [] _ fun c hc => congrArg T.path (q2 c ⟨hc.length_le.trans ha, fun i hi => hl i (hc.subset hi)⟩)
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := q3 a ⟨ha, hl⟩
  refine ⟨(q2 a ⟨ha, hl⟩).symm, ?_, ?_, fun j hj => ?_⟩
  · rw [hr, b1]
  · rw [hr, b2, b3]
  · rw [hr, b1]; exact b4 j (Finset.mem_range.2 hj)

end CriticalFK.P1229
#print axioms CriticalFK.P1229.alike_eventually
#print axioms CriticalFK.P1229.alike_null
#print axioms CriticalFK.P1229.Alike.near
