import CriticalFK.P1879Rim
import CriticalFK.P1879Law
import CriticalFK.P1697Typical
import CriticalFK.P1483

/-! P1879: at a typical sample, an address with birth b has, from some size on, a caller whose list is the one of the fresh caller at b;
the old slots are one piece of its boundary; the place of label i on the birth rim converges to `ent`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48 P1160 P1691 P560 P1697
open P964 (limT)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The tree of one side. -/
abbrev lim (p : PrimaryData Ω) (ω : Ω) (s : Bool) : SideTree := side (p.limit ω).tree s

theorem fresh_ev (T : Typ p ω) (s : Bool) (a : List ℕ) : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s a) = some c →
    (c.fresh = false ↔ Goes (lim p ω s) a) := by
  filter_upwards [P964.fresh_fin T.conv (T.keyed (sideAddress s a))] with j h c hc
  rw [hc, (keyed_label T _ 0).2] at h
  rw [← goes_iff]
  have hr : ((p.limit ω).tree (sideAddress s a)).isRight = true := by
    obtain ⟨v, hv, -⟩ := P964.present T.conv.good (sideAddress s a)
    rw [hv]; rfl
  have h : c.fresh = decide (sourceOf ((p.limit ω).tree (sideAddress s a)) ≠ 0) := by simpa using h
  rw [h]
  unfold P560.Inherits
  simp [hr]

/-- What is known of the caller c at an address and the fresh caller b at its birth. -/
structure Kin {k : ℕ} (x : FiniteSample k) (c b : FanCaller (ST1.representative x.1.1)) : Prop where
  fresh : b.fresh = true
  key : c.poolKey = b.poolKey
  rim : c.originalRim = b.originalRim
  lined : Lined (x := x) c
  clear : P964.Clear x c
  pos : 0 < c.disk.filling.1

theorem clear_ev (T : Typ p ω) (A : S12.Address) : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) A = some c ∧ 0 < c.disk.filling.1 ∧
    P964.Clear (p.finite j ω).2.1 c := by
  filter_upwards [data_ev T A] with j ⟨c, h1, h2, h3, _⟩ using ⟨c, h1, h2, h3⟩

theorem full_of (T : Typ p ω) : P1483.Full p ω := fun A => T.conv.caller A

/-- **The birth of a list.** -/
theorem kin_ev (T : Typ p ω) {s : Bool} {b a : List ℕ} (H : Born (lim p ω s) b a) : ∀ᶠ j in atTop, ∃ c d,
    finiteCaller (p.finite j ω) (sideAddress s a) = some c ∧ finiteCaller (p.finite j ω) (sideAddress s b) = some d ∧
      Kin (p.finite j ω).2.1 c d := by
  obtain ⟨⟨r, rfl⟩, h1, h2⟩ := H
  induction r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    filter_upwards [clear_ev T (sideAddress s b), fresh_ev T s b] with j ⟨c, q1, q2, q3⟩ hf
    have hf : c.fresh = true := by
      by_contra hn
      exact h1 ((hf c q1).1 (by simpa using hn))
    refine ⟨c, c, q1, q1, hf, rfl, rfl, ?_, q3, q2⟩
    rcases q3.shape with ⟨-, D, b, rfl⟩ | ⟨h, -⟩
    · exact lined_fresh D b
    · rw [hf] at h; cases h
  | append_singleton r k ih =>
    have ih := ih fun b' g1 g2 => h2 b' g1 (g2.trans ⟨[k], by simp⟩)
    have h3 := h2 (b ++ (r ++ [k])) ⟨_, rfl⟩ (List.prefix_refl _) (by simp)
    rw [← List.append_assoc] at h3 ⊢
    obtain ⟨v, hv, -⟩ := P964.present T.conv.good (sideAddress s (b ++ r))
    obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step T.base (full_of T) hv k
    rw [show P873.child (sideAddress s (b ++ r)) k = sideAddress s (b ++ r ++ [k]) from childAddress_side s _ k] at hk
    filter_upwards [ih, hk, fresh_ev T s (b ++ r ++ [k]), clear_ev T (sideAddress s (b ++ r ++ [k]))]
      with j ⟨c, d, q1, q2, q3⟩ ⟨e, c', q4, q5, q6⟩ hf ⟨c'', q7, q8, q9⟩
    cases q1.symm.trans q5
    cases q6.symm.trans q7
    have hf := (hf _ q6).2 h3
    have he : e ∈ callerTrace (p.finite j ω).2.1 c := by
      have := List.mem_of_getElem? q4
      simpa [requestTrace, q1] using this
    cases ht : c.target (p.finite j ω).2.1 with
    | none => simp [callerTrace, ht] at he
    | some t =>
      obtain ⟨g1, -, g3, g4⟩ := child_lined (P964.finite_valid q1) ht q3.clear q3.lined he hf
      exact ⟨_, d, q6, q2, q3.fresh, g3.trans q3.key, g4.trans q3.rim, g1, q9, q8⟩

theorem same_target {k : ℕ} {x : FiniteSample k} {c b : FanCaller (ST1.representative x.1.1)} (h1 : c.poolKey = b.poolKey)
    (h2 : c.originalRim = b.originalRim) (i : ℕ) : c.targetAt x i = b.targetAt x i := by
  unfold FanCaller.targetAt; rw [h1, h2]

/-- **Presence of a label** is decided by the limit. -/
theorem here_ev (T : Typ p ω) (s : Bool) (a : List ℕ) (i : ℕ) : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (sideAddress s a) = some c →
    ∃ u, c.targetAt (p.finite j ω).2.1 i = some u ∧ u ∈ c.originalRim ∧ (u ∈ c.disk.boundary ↔ Here (lim p ω s) a i) := by
  have key : ∀ᶠ j in atTop, ∀ c u, finiteCaller (p.finite j ω) (sideAddress s a) = some c → c.targetAt (p.finite j ω).2.1 i = some u →
      0 < c.disk.filling.1 → (u ∈ c.disk.boundary ↔ Here (lim p ω s) a i) := by
    by_cases h : Present (p.limit ω).tree (sideAddress s a) i
    · filter_upwards [(label_lim' T (sideAddress s a) i).eventually_lt_const h] with j h1 c u hc hu hp
      have h' : Here (lim p ω s) a i := by unfold Here; rw [← lab_eq]; exact h
      refine iff_of_true ?_ h'
      rw [label_fin hc hu, div_lt_one (by exact_mod_cast hp), ← P656.boundary_length] at h1
      exact List.idxOf_lt_length_iff.1 (by exact_mod_cast h1)
    · filter_upwards [absent_ev T h] with j h1 c u hc hu _
      have h' : ¬ Here (lim p ω s) a i := by unfold Here; rw [← lab_eq]; exact h
      exact iff_of_false (fun hm => (List.idxOf_lt_length_iff.2 hm).ne (h1 c u hc hu)) h'
  filter_upwards [key, data_ev T (sideAddress s a)] with j h ⟨c, h1, h2, h3, h4, _⟩ c' hc'
  cases h1.symm.trans hc'
  obtain ⟨u, hu, hr⟩ := all_targets (x := p.finite j ω) h4 i
  exact ⟨u, hu, hr, h c u h1 hu h2⟩

/-- The place in a list which starts at another slot. -/
theorem idx_rotate {L : List ℕ} (hn : L.Nodup) {u n : ℕ} (hu : u ∈ L) (h : n < L.length) :
    ((L.rotate n).idxOf u : ℝ) / L.length = Int.fract ((L.idxOf u : ℝ) / L.length - (n : ℝ) / L.length) := by
  have hq := List.idxOf_lt_length_iff.2 hu
  have hL : (0 : ℝ) < L.length := by exact_mod_cast (by omega : 0 < L.length)
  set q := L.idxOf u with hqd
  have key : ∀ m, m < L.length → (m + n) % L.length = q → (L.rotate n).idxOf u = m := by
    intro m hm he
    have h1 : (L.rotate n)[m]'(by rwa [List.length_rotate]) = u := by
      rw [List.getElem_rotate]
      have : L[q] = u := List.getElem_idxOf hq
      rw [← this]
      congr 1
    have := (List.nodup_rotate.2 hn : (L.rotate n).Nodup).idxOf_getElem m (by rwa [List.length_rotate])
    rwa [h1] at this
  rcases le_or_gt n q with h1 | h1
  · rw [key (q - n) (by omega) (by rw [Nat.sub_add_cancel h1, Nat.mod_eq_of_lt hq]), Nat.cast_sub h1, ← sub_div]
    have h1' : (n : ℝ) ≤ q := by exact_mod_cast h1
    refine (Int.fract_eq_self.2 ⟨div_nonneg (by linarith) hL.le, ?_⟩).symm
    rw [div_lt_one hL]
    have : (q : ℝ) < L.length := by exact_mod_cast hq
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  · rw [key (q + L.length - n) (by omega) (by rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hq]),
      Nat.cast_sub (by omega), ← sub_div]
    push_cast
    have e : ((q : ℝ) + L.length - n) / L.length = ((q : ℝ) - n) / L.length + 1 := by field_simp; ring
    rw [e, ← Int.fract_add_one]
    refine (Int.fract_eq_self.2 ⟨?_, ?_⟩).symm
    · have : (n : ℝ) < L.length := by exact_mod_cast h
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      rw [← e]; exact div_nonneg (by linarith) hL.le
    · have : (q : ℝ) < n := by exact_mod_cast h1
      have := div_neg_of_neg_of_pos (show (q : ℝ) - n < 0 by linarith) hL
      linarith

/-- **The place of label i on the birth rim.** -/
theorem place_lim (T : Typ p ω) {s : Bool} {b : List ℕ} (hb : ¬ Goes (lim p ω s) b) {i : ℕ} (hi : 0 < ent (lim p ω s) b i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) (sideAddress s b) = some d → ∀ u, d.targetAt (p.finite j ω).2.1 i = some u →
      |(d.originalRim.idxOf u : ℝ) / d.disk.filling.1 - ent (lim p ω s) b i| < ε := by
  set A := sideAddress s b
  set θ := labelAt (p.limit ω).tree A i - sourceOf ((p.limit ω).tree A) with hθ
  have eθ : ent (lim p ω s) b i = Int.fract θ := by
    unfold ent
    rw [← lab_eq, hθ]
    congr 2
    change (slim ((p.limit ω).tree A)).2.1 = _
    unfold slim sourceOf
    cases (p.limit ω).tree A <;> rfl
  have hne : θ ≠ ⌊θ⌋ := fun h => by
    rw [eθ, Int.fract, ← h, sub_self] at hi; exact lt_irrefl _ hi
  have hF : ∀ᶠ y in 𝓝 θ, |Int.fract y - Int.fract θ| < ε := (continuousAt_fract hne).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hF⟩ := Metric.eventually_nhds_iff.1 hF
  have hl := ((label_lim' T A i).sub (source_lim' T A)).eventually (Metric.ball_mem_nhds θ (half_pos hδ))
  filter_upwards [hl, P964.fin_len T.base.scale T.conv A (half_pos hδ), data_ev T A, fresh_ev T s b, here_ev T s b i]
    with j h1 h2 ⟨c, q1, q2, q3, q4, q5, q6⟩ hf hu d hd u hut
  cases q1.symm.trans hd
  have hL : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast q2
  have hf : c.fresh = true := by
    by_contra hn; exact hb ((hf c q1).1 (by simpa using hn))
  obtain ⟨u', hu1, hu2, -⟩ := hu c q1
  cases hu1.symm.trans hut
  have hr : c.originalRim = c.disk.boundary.rotate c.sourceIndex := by
    rcases q3.shape with ⟨-, D, b, rfl⟩ | ⟨h, -⟩
    · rfl
    · rw [hf] at h; cases h
  have hub : u ∈ c.disk.boundary := by rw [hr, List.mem_rotate] at hu2; exact hu2
  rw [hr, eθ, ← P656.boundary_length, idx_rotate (P656.boundary_nodup _ q3.inj) hub q5, P656.boundary_length]
  refine hF ?_
  rw [Real.dist_eq, label_fin q1 hut] at h1
  have h3 : |(c.sourceIndex : ℝ) / c.disk.filling.1 - sourceOf (tr p ω j A)| ≤ 1 / c.disk.filling.1 := by
    rw [show (c.sourceIndex : ℝ) / c.disk.filling.1 - sourceOf (tr p ω j A) =
      ((c.sourceIndex : ℝ) - sourceOf (tr p ω j A) * c.disk.filling.1) / c.disk.filling.1 by field_simp, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right q6 hL.le
  have h4 := h2 c q1
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at h1
  rw [abs_le] at h3
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

end CriticalFK.P1879
