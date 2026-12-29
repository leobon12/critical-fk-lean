import CriticalFK.P2253Tree
import CriticalFK.P2179Plan
import CriticalFK.P2249Site

/-! P2253, part 3: **`P2179.Gap6`**, common slots are consecutive. What a piece creates or consumes lies, away from its ends, on one `Place` (rim or side of a caller), and its numbers are those of the place up to a constant and the direction (`Sits`):
passages and terminals by `P2221.sweeps_of`, `P2222.lasts_of`, slices by the exact numbers of `P2249`. Then `agree_ev` compares the two places. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2253
open I01 S08 P1548 P2153 P2179
open P965 (innerBefore)
open P2178 (Shown SlotAt RimAt sideName)
open P2177 (Site)
open P2036 (nd)
open P598 (kid)

/-- If the list F has an entry with a number between u and w, all such entries stand on one place X of the caller g, with the numbers K + m or K - m. -/
def Sits (x : PalmSample) (g : S12.Address) (F : List (ℕ × ℕ)) (u w : ℝ) : Prop :=
  ∀ p ∈ F, u ≤ p.2 → (p.2 : ℝ) ≤ w → ∃ X τ K, Place x g X ∧ (τ = 1 ∨ τ = -1) ∧ ∀ q ∈ F, u ≤ q.2 → (q.2 : ℝ) ≤ w → ∃ n : ℕ, X[n]? = some q.1 ∧ (n : ℤ) = K + τ * q.2

/-- Moreover no slot of the place is left out. -/
def Fills (x : PalmSample) (g : S12.Address) (F : List (ℕ × ℕ)) (u w : ℝ) : Prop :=
  ∀ p ∈ F, u ≤ p.2 → (p.2 : ℝ) ≤ w → ∃ X τ K, Place x g X ∧ (τ = 1 ∨ τ = -1) ∧ (∀ q ∈ F, u ≤ q.2 → (q.2 : ℝ) ≤ w → ∃ n : ℕ, X[n]? = some q.1 ∧ (n : ℤ) = K + τ * q.2) ∧
    ∀ (ℓ m n : ℕ), u ≤ m → (m : ℝ) ≤ w → X[n]? = some ℓ → (n : ℤ) = K + τ * m → (ℓ,m) ∈ F

variable {x : PalmSample} {g : S12.Address} {F : List (ℕ × ℕ)} {u w : ℝ}

theorem Fills.sits (h : Fills x g F u w) : Sits x g F u w := fun p a b c => by
  obtain ⟨X, τ, K, h1, h2, h3, -⟩ := h p a b c
  exact ⟨X, τ, K, h1, h2, h3⟩

theorem side_place {i : ℕ} {z} {k : Fin 2} (h : requestState x g i = some z) : Place x g (z.frame.sideList (P1798.sg k)) := .inr ⟨i, z, _, h, rfl⟩

theorem label_len {b : SlotFrame} {k : Fin 2} {m ℓ : ℕ} (h : (sideLabels b (sideName k))[m]? = some (ℓ,m)) : m ≤ (b.sideList (P1798.sg k)).length := by
  have := (List.getElem?_eq_some_iff.1 h).1
  unfold sideLabels at this
  simp only [List.length_zipIdx, List.length_cons, List.length_reverse] at this
  exact Nat.lt_succ_iff.1 this

section limit
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

theorem fills_side {q : BoundaryPort} {a : S12.Address} {H : ℕ → ℕ} {k : Fin 2} {L α β : ℝ} (hP : Tendsto y.primary.scale atTop atTop) (h : Shown y (b.face y q) (fun j => SlotAt y b.ω j a (H j) k) L) (hα : 0 < α) (hβ : β < L) :
    ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) a (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  filter_upwards [h.2 β hβ, hP.eventually_gt_atTop 0] with j k1 k2 p hp p1 p2
  have pos : ∀ {m : ℕ}, α * y.primary.scale j ≤ m → 0 < m := fun h => by exact_mod_cast (mul_pos hα k2).trans_le h
  obtain ⟨z, hz, -⟩ := (k1 p.2 p.1 p2).1 hp
  refine ⟨z.frame.sideList (P1798.sg k), -1, (z.frame.sideList (P1798.sg k)).length, side_place hz, .inr rfl, fun q hq q1 q2 => ?_, fun ℓ m n m1 m2 hn e => ?_⟩
  · obtain ⟨z', hz', h1⟩ := (k1 q.2 q.1 q2).1 hq
    cases hz.symm.trans hz'
    have hl := label_len h1
    exact ⟨_, P2217.label_back _ _ (pos q1) hl h1, by omega⟩
  · have hl := (List.getElem?_eq_some_iff.1 hn).1
    have hm := pos m1
    refine (k1 m ℓ m2).2 hm ⟨z, hz, P2217.label_at _ _ hm (by omega) ?_⟩
    rw [show (z.frame.sideList (P1798.sg k)).length - m = n by omega]; exact hn

theorem fills_rim {q : BoundaryPort} {a : S12.Address} {L α β : ℝ} (hP : Tendsto y.primary.scale atTop atTop) (h : Shown y (b.face y q) (fun j => RimAt y b.ω j a) L) (hα : 0 < α) (hβ : β < L) :
    ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) a (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  filter_upwards [h.2 β hβ, hP.eventually_gt_atTop 0] with j k1 k2 p hp p1 p2
  obtain ⟨c, hc, -⟩ := (k1 p.2 p.1 p2).1 hp
  refine ⟨_, 1, 0, .inl ⟨c, hc, rfl⟩, .inl rfl, fun q hq q1 q2 => ?_, fun ℓ m n m1 m2 hn e => ?_⟩
  · obtain ⟨c', hc', h1⟩ := (k1 q.2 q.1 q2).1 hq
    cases hc.symm.trans hc'
    exact ⟨_, h1, by ring⟩
  · obtain rfl : n = m := by omega
    exact (k1 n ℓ m2).2 (by exact_mod_cast (mul_pos hα k2).trans_le m1) ⟨c, hc, hn⟩

/-- An interface without length has no entries between two positive depths below its length. -/
theorem fills_quiet {q : BoundaryPort} {a : S12.Address} {L α β : ℝ} (hP : Tendsto y.primary.scale atTop atTop) (h : b.Reach y q 0) (hL : b.Reach y q L) (hα : 0 < α) (hβ : β < L) :
    ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) a (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  obtain rfl := tendsto_nhds_unique hL h
  filter_upwards [hP.eventually_gt_atTop 0] with j k2 p _ p1 p2
  exact absurd (p1.trans p2) (not_le.2 ((mul_neg_of_neg_of_pos hβ k2).trans (mul_pos hα k2)))

/-- **Two interfaces on places are tight.** -/
theorem tight_of (S : P1860.Fit y b.ω) (hF : ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit b.ω) A)) {s t : BoundaryPort} (a c : S12.Address)
    (h1 : ∀ L α β, b.Reach y s L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) a (b.face y s j) (α * y.primary.scale j) (β * y.primary.scale j))
    (h2 : ∀ L α β, b.Reach y t L → 0 < α → β < L → ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) c (b.face y t j) (α * y.primary.scale j) (β * y.primary.scale j)) : Tight y b s t := by
  intro L M hL hM α β γ η hα hβ hγ hη
  obtain ⟨δ, d0, hd⟩ := agree_ev S hF a c
  refine ⟨δ, d0, ?_⟩
  filter_upwards [hd, h1 L α β hL hα hβ, h2 M γ η hM hγ hη, S.sam.fine.base.scale.eventually_gt_atTop 0] with j k1 k2 k3 k4
  intro p hp p' hp' q hq q' hq' e e' p1 pp p2 q1 q2 q1' q2' m m'
  have p3 : (p.2 : ℝ) ≤ β * y.primary.scale j := le_trans (by exact_mod_cast pp.le) p2
  have p4 : α * y.primary.scale j ≤ p'.2 := p1.trans (by exact_mod_cast pp.le)
  obtain ⟨X, σ, K, hX, hσ, X1⟩ := k2 p hp p1 p3
  obtain ⟨Y, ρ, N, hY, hρ, Y1, Y2⟩ := k3 q hq q1 q2
  obtain ⟨n, n1, n2⟩ := X1 p hp p1 p3
  obtain ⟨n', n1', n2'⟩ := X1 p' hp' p4 p2
  obtain ⟨r, r1, r2⟩ := Y1 q hq q1 q2
  obtain ⟨r', r1', r2'⟩ := Y1 q' hq' q1' q2'
  rw [e] at r1
  rw [e'] at r1'
  have hw := Nat.floor_le (mul_nonneg d0.le k4.le)
  have w1 : |(p'.2 : ℤ) - p.2| ≤ ⌊δ * y.primary.scale j⌋₊ := by
    rw [abs_of_nonneg (by omega)]
    have : p'.2 - p.2 ≤ ⌊δ * y.primary.scale j⌋₊ := Nat.le_floor (by rw [Nat.cast_sub pp.le]; exact m)
    omega
  have w2 : |(q'.2 : ℤ) - q.2| ≤ ⌊δ * y.primary.scale j⌋₊ := by
    have : (|(q'.2 : ℤ) - q.2|).toNat ≤ ⌊δ * y.primary.scale j⌋₊ := Nat.le_floor (by
      have h : (((|(q'.2 : ℤ) - q.2|).toNat : ℤ) : ℝ) = |(q'.2 : ℝ) - q.2| := by rw [Int.toNat_of_nonneg (abs_nonneg _)]; push_cast; rfl
      rw [← h] at m'; exact_mod_cast m')
    omega
  obtain ⟨τ, t1, t2, t3⟩ := k1 _ hw X Y hX hY n n' r r' p.1 p'.1 n1 n1' r1 r1'
    (by rw [show (n' : ℤ) - n = σ * ((p'.2 : ℤ) - p.2) by rw [n2, n2']; ring]; rcases hσ with rfl | rfl <;> simpa [abs_sub_comm] using w1)
    (by rw [show (r' : ℤ) - r = ρ * ((q'.2 : ℤ) - q.2) by rw [r2, r2']; ring]; rcases hρ with rfl | rfl <;> simpa [abs_sub_comm] using w2)
  have key : (q'.2 : ℤ) - q.2 = ρ * τ * σ * ((p'.2 : ℤ) - p.2) := by
    rw [n2, n2', r2, r2'] at t2
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases t1 with rfl | rfl <;> omega
  refine ⟨ρ * τ * σ, by rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases t1 with rfl | rfl <;> simp, key, fun f hf f1 f2 => ?_⟩
  obtain ⟨o, o1, o2⟩ := X1 f hf (p1.trans (by exact_mod_cast f1)) (le_trans (by exact_mod_cast f2) p2)
  obtain ⟨v, i, i1, i2, i3⟩ := t3 o (by rcases hσ with rfl | rfl <;> omega) (by rcases hσ with rfl | rfl <;> omega)
  cases o1.symm.trans i1
  -- the number in t
  have range : min q.2 q'.2 ≤ q.2 + ρ * τ * σ * ((f.2 : ℤ) - p.2) ∧ q.2 + ρ * τ * σ * ((f.2 : ℤ) - p.2) ≤ max q.2 q'.2 := by
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases t1 with rfl | rfl <;> omega
  obtain ⟨d, hdd⟩ : ∃ d : ℕ, (d : ℤ) = q.2 + ρ * τ * σ * ((f.2 : ℤ) - p.2) := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  rw [← hdd] at range
  have lo : (min q.2 q'.2 : ℕ) ≤ d := by omega
  have up : d ≤ (max q.2 q'.2 : ℕ) := by omega
  refine ⟨(f.1,d), Y2 f.1 d i ?_ ?_ i2 ?_, rfl, by rw [hdd]; ring⟩
  · refine le_trans ?_ (Nat.cast_le.2 lo)
    rcases min_choice q.2 q'.2 with h | h <;> rw [h] <;> assumption
  · refine le_trans (Nat.cast_le.2 up) ?_
    rcases max_choice q.2 q'.2 with h | h <;> rw [h] <;> assumption
  · rw [hdd]
    rw [o2, n2, r2] at i3
    rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases t1 with rfl | rfl <;> omega

/-! ### Slices -/

/-- Entries away from both ends. -/
theorem sits_of {q : BoundaryPort} {a : S12.Address} (hP : Tendsto y.primary.scale atTop atTop)
    (H : ∀ᶠ j in atTop, ∃ X τ K, Place (y.primary.finite j b.ω) a X ∧ (τ = 1 ∨ τ = -1) ∧ ∀ ℓ m, (ℓ,m) ∈ b.face y q j → 2 ≤ m → m + 2 ≤ (b.face y q j).length → ∃ n : ℕ, X[n]? = some ℓ ∧ (n : ℤ) = K + τ * m) :
    ∀ L α β, b.Reach y q L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) a (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  intro L α β hL hα hβ
  filter_upwards [H, P2223.near_of hP hL (show 0 < (L - β) / 2 by linarith), hP.eventually_ge_atTop (2 / α), hP.eventually_ge_atTop (4 / (L - β))] with j ⟨X, τ, K, h1, h2, h3⟩ k1 k2 k3 p _ _ _
  refine ⟨X, τ, K, h1, h2, fun p' hp' q1 q2 => h3 p'.1 p'.2 hp' ?_ ?_⟩
  · rw [div_le_iff₀ hα] at k2
    have : (2 : ℝ) ≤ p'.2 := by linarith
    exact_mod_cast this
  · rw [div_le_iff₀ (by linarith)] at k3
    have : ((p'.2 + 2 : ℕ) : ℝ) ≤ (b.face y q j).length := by push_cast; linarith [(abs_le.1 k1).1]
    exact_mod_cast this

/-- **A slice of a picked child**: outer side on a side of the mother just after the step, inner side on the rim of the child. -/
theorem chunk_sits (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {A a : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests b.h)[i]? = some (.chunk A ε t t')) (hb : P1995.TreeName (surfaceInput y b.ω) A a)
    {n : ℕ} (hn : P1995.Picks (surfaceInput y b.ω) a true ε (b.u.2[i]?.getD 0) n) (h1 : mosaicTime b.u t < mosaicTime b.u t') (h2 : mosaicTime b.u t' ≤ 1) : ∀ k < 2, ∃ d,
    ∀ L α β, b.Reach y (i,true,k) L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) d (b.face y (i,true,k) j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  obtain ⟨run, I, st⟩ := P2249.chunk_ring S hl hr hb hn
  have hP := run.scale
  have cuts : ∀ R : ℕ, ⌊(R : ℝ) * mosaicTime b.u t⌋₊ ≤ ⌊(R : ℝ) * mosaicTime b.u t'⌋₊ ∧ ⌊(R : ℝ) * mosaicTime b.u t'⌋₊ ≤ R := fun R =>
    ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)), Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)⟩
  intro k hk
  interval_cases k
  · refine ⟨a, sits_of hP ?_⟩
    filter_upwards [st 1 one_pos] with j ⟨z, e, s, runs, c, X⟩
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 2, s = P1798.sg κ := by cases s; exacts [⟨0, rfl⟩, ⟨1, by simp [P1798.sg]⟩]
    obtain ⟨c1, c2⟩ := cuts runs.length
    set lo := ⌊(runs.length : ℝ) * mosaicTime b.u t⌋₊
    set hi := ⌊(runs.length : ℝ) * mosaicTime b.u t'⌋₊
    have hf : b.face y (i,true,0) j = _ := X.outer
    obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step (P1172.event_face X.event X.step) (P874.valid_pos X.event.1)
    have hlen : (b.face y (i,true,0) j).length ≤ hi - lo := by rw [hf]; exact (List.length_filter_le _ _).trans_eq (P2223.outer_length H c1 c2)
    set N := (e.after.frame.sideList (P1798.sg κ)).length with hN
    refine ⟨_, if P1798.sg κ = .left then -1 else 1, if P1798.sg κ = .left then (N : ℤ) - (lo - 1) else (N : ℤ) - (hi - 1), side_place (k := κ) X.state, by split_ifs <;> simp, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', r, E, r0, -, r2, r3⟩ := P2249.outer_num X.exact X.event X.step c2 m1 (m2.trans hlen)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    have hl := label_len (k := κ) r3
    refine ⟨N - r, P2217.label_back _ κ r0 hl r3, ?_⟩
    rw [Nat.cast_sub hl, r2]
    split_ifs <;> ring
  · refine ⟨kid a n, sits_of hP ?_⟩
    filter_upwards [st 1 one_pos, run.outer_top.eventually_gt_atTop 0] with j ⟨z, e, s, runs, c, X⟩ k1
    have ho : (P1867.panelAt y.primary b.ω b.u b.h i (.chunk A ε t t') j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
    rw [ho] at k1
    have k1 : 0 < runs.length := by exact_mod_cast k1
    obtain ⟨c1, c2⟩ := cuts runs.length
    set lo := ⌊(runs.length : ℝ) * mosaicTime b.u t⌋₊
    set hi := ⌊(runs.length : ℝ) * mosaicTime b.u t'⌋₊
    have hF := P1172.event_face X.event X.step
    have hf : b.face y (i,true,1) j = _ := X.inner
    obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step hF (P874.valid_pos X.event.1)
    have hlen := P2223.inner_length' H k1 c1 c2
    rw [← hf] at hlen
    refine ⟨_, -1, if (!decide (s = .left)) = true then (innerBefore (facePanel (y.primary.finite j b.ω).2.1 z e) hi : ℤ) else (runs.sum : ℤ) - innerBefore (facePanel (y.primary.finite j b.ω).2.1 z e) lo, .inl ⟨_, X.child, rfl⟩, .inr rfl, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', r, E, r1, r2⟩ := P2249.inner_num ((P656.boundary_length _).trans hF.2.1.symm) H k1 c1 c2 (show 0 < m by omega) (by omega)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    exact ⟨r, by rw [P505.detachedCaller_disk]; exact r2, by rw [r1]; ring⟩

/-- **A slice of the central ring.** -/
theorem central_sits (S : Site y b.ω b.u) {i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests b.h)[i]? = some (.central t t')) (h1 : mosaicTime b.u t < mosaicTime b.u t') (h2 : mosaicTime b.u t' ≤ 1) : ∀ k < 2, ∃ d,
    ∀ L α β, b.Reach y (i,true,k) L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) d (b.face y (i,true,k) j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  obtain ⟨run, hB⟩ := P2137.central_run S.seen
  have hP := run.scale
  have cuts : ∀ R : ℕ, ⌊(R : ℝ) * mosaicTime b.u t⌋₊ ≤ ⌊(R : ℝ) * mosaicTime b.u t'⌋₊ ∧ ⌊(R : ℝ) * mosaicTime b.u t'⌋₊ ≤ R := fun R =>
    ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)), Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)⟩
  have face : ∀ {j : ℕ}, ∀ k < 2, b.face y (i,true,k) j = (centralPanel (y.primary.finite j b.ω)).interface ⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t⌋₊ ⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t'⌋₊ (decide (k = 0)) := by
    intro j k hk
    change chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u (i,true,k) = _
    rw [P1648.port_read hr]
    interval_cases k <;> rfl
  have big : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j b.ω) := by
    filter_upwards [hB, run.outer_top.eventually_gt_atTop 0] with j h1 h2
    rw [h1] at h2; exact_mod_cast h2
  intro k hk
  interval_cases k
  · refine ⟨[], sits_of hP ?_⟩
    filter_upwards [P2232.roots S.seen] with j ⟨pair, p1, p2, _⟩
    obtain ⟨c1, c2⟩ := cuts (palmBlue (y.primary.finite j b.ω))
    have bl : pair.1.boundary.length = palmBlue (y.primary.finite j b.ω) := (P656.boundary_length _).trans (P1178.blue_perimeter p2)
    have H := P1646.central_ring p1
    have hf := face (j := j) 0 (by omega)
    have hlen := P2223.outer_length H c1 c2
    simp only [decide_true] at hf
    rw [← hf] at hlen
    refine ⟨_, 1, (⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t⌋₊ : ℤ), .inl ⟨_, p2, rfl⟩, .inl rfl, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', E, r⟩ := P2249.blue_num (m := m) (lo := ⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t⌋₊) (hi := ⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t'⌋₊) bl H c2 (by omega)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    exact ⟨_, r, by push_cast; ring⟩
  · refine ⟨[0], sits_of hP ?_⟩
    filter_upwards [P2232.roots S.seen, big] with j ⟨pair, p1, _, p2⟩ j4
    obtain ⟨c1, c2⟩ := cuts (palmBlue (y.primary.finite j b.ω))
    have red : pair.2.filling.1 = palmRed (y.primary.finite j b.ω) := by
      have h1 := p1
      unfold embeddedCut at h1
      obtain ⟨q, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      split_ifs at h1 with h
      cases Option.some.inj h1
      rfl
    have H := P1646.central_ring p1
    have hf := face (j := j) 1 (by omega)
    have hlen := P2223.inner_length' H j4 c1 c2
    simp only [one_ne_zero, decide_false] at hf
    rw [← hf] at hlen
    refine ⟨_, -1, (palmRed (y.primary.finite j b.ω) : ℤ) - innerBefore (centralPanel (y.primary.finite j b.ω)) ⌊(palmBlue (y.primary.finite j b.ω) : ℝ) * mosaicTime b.u t⌋₊, .inl ⟨_, p2, rfl⟩, .inr rfl, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', r, E, r1, r2⟩ := P2249.inner_num ((P656.boundary_length _).trans red) H j4 c1 c2 (show 0 < m by omega) (by omega)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    exact ⟨r, r2, by rw [r1]; simp only [Bool.false_eq_true, ite_false]; ring⟩

/-! ### One block -/

omit [MeasurableSpace Ω] in
theorem reads_at (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) {p i : ℕ} {P : Part} (hs : b.Spot p i P) : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
  obtain ⟨l1, h1⟩ := List.getElem?_eq_some_iff.1 hs.1
  obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.1 hs.2
  rw [← h1, ← h2]
  exact (List.forall₂_iff_get.1 hR).2 p l1 l2

/-- **What a piece creates.** -/
theorem created (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) (e : surfaceInput y b.ω = b.r.1.1) (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) (W : P2178.Sweeps y b) (T : P2178.Lasts y b) {p i : ℕ} {P : Part} (hs : b.Spot p i P)
    (hp : Proper b.r.1.1 P) {k : ℕ} (hk : k < 2) : ∃ d, ∀ L α β, b.Reach y (i,true,k) L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) d (b.face y (i,true,k) j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  have hP := S.mark.base.scale
  have hQ := reads_at hR hs
  rw [← e] at hQ
  cases P with
  | sweep a c d =>
    obtain ⟨s, t, nd, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨F, H, -, -, f3⟩ := W p i a c d hs s t nd h2 h3 h1 h4 h5
    obtain ⟨E, L, L', -, -, -, g⟩ := f3 ⟨k, hk⟩
    refine ⟨a, fun M α β hM hα hβ => ?_⟩
    obtain rfl := tendsto_nhds_unique hM g.1
    exact (fills_side hP g hα hβ).mono fun j h => h.sits
  | rest a c => exact ⟨[], fun L α β hL hα hβ => (fills_quiet hP ((T p i _ hs).1 k hk) hL hα hβ).mono fun j h => h.sits⟩
  | bridge a n => exact ⟨[], fun L α β hL hα hβ => (fills_quiet hP ((T p i _ hs).2 k hk) hL hα hβ).mono fun j h => h.sits⟩
  | slice a n c d =>
    obtain ⟨A, ε, t, t', hr, hA, hn, -, -⟩ := hQ
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨-, -, -, -, q1, q2⟩ := P2135.chunk_cuts h0
    exact chunk_sits S hl hr hA hn q2 q1 k hk
  | central c d =>
    obtain ⟨t, t', hr, -, -⟩ := hQ
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨-, -, -, -, q1, q2⟩ := P2135.central_cuts h0
    exact central_sits S hr q2 q1 k hk

/-- **What a piece consumes.** -/
theorem eaten (hP : Tendsto y.primary.scale atTop atTop) (W : P2178.Sweeps y b) (T : P2178.Lasts y b) {p i : ℕ} {Q : Part} (hs : b.Spot p i Q) (hp : Proper b.r.1.1 Q) {l : ℕ} (hk : l < 2) :
    ∃ d, ∀ L α β, b.Reach y (i,false,l) L → 0 < α → β < L → ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) d (b.face y (i,false,l) j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  rcases consumed W T hs hp hk with h | ⟨a, nd, -, ⟨N, h⟩ | ⟨s, F, k, N, -, -, h⟩⟩
  · exact ⟨[], fun L α β hL hα hβ => fills_quiet hP h hL hα hβ⟩
  · refine ⟨a, fun M α β hM hα hβ => ?_⟩
    obtain rfl := tendsto_nhds_unique hM h.1
    exact fills_rim hP h hα hβ
  · refine ⟨a, fun M α β hM hα hβ => ?_⟩
    obtain rfl := tendsto_nhds_unique hM h.1
    exact fills_side hP h hα hβ

end limit

/-- **`P2179.Gap6`.** The two hypotheses are the named steps of `P2179.Gap4_plan`. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2179.Gap6 := by
  intro Ω _ _ y hy q _ K W _ _
  refine ⟨{ω | (∀ᵐ u ∂mosaicMarkLaw, Site y ω u) ∧ ∀ A, P1644.NodeTyp (P1160.val (y.primary.limit ω) A)}, univ, (P2177.site_ae h1 h3 hy).and (P2217.fine_ae h1 h3 hy), .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  filter_upwards [hω.1] with u S c J π H p i P s j Q sp sq k hk l hl
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  have hc : ∀ᶠ j in atTop, c.1.Realized (y.primary.finite j ω) (y.primary.scale j) u := hb.mono fun j hj => hj.2
  have L : P1311.Legal y.primary ω u c.1.key.requests := hc.mono fun j hj => hj.1.2.1
  have W := P2221.sweeps_of (b := ⟨ω,r,u,c,J,π⟩) S hc e H.2.2.1
  have T := P2222.lasts_of (b := ⟨ω,r,u,c,J,π⟩) S L (hc.mono fun j hj => hj.1.2.2.1) e H.2.2.1
  obtain ⟨d, h⟩ := created (b := ⟨ω,r,u,c,J,π⟩) S L e H.2.2.1 W T sp (H.2.2.2.1.proper P (List.mem_of_getElem? sp.2)) hk
  obtain ⟨d', h'⟩ := eaten (b := ⟨ω,r,u,c,J,π⟩) S.mark.base.scale W T sq (H.2.2.2.1.proper Q (List.mem_of_getElem? sq.2)) hl
  exact tight_of (b := ⟨ω,r,u,c,J,π⟩) S.fit hω.2 d d' h h'

end CriticalFK.P2253
#print axioms CriticalFK.P2253.Gap6_of
#check (CriticalFK.P2253.Gap6_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2179.Gap6)
