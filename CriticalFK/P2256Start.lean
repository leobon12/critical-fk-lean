import CriticalFK.P2256Tops

/-! P2256, part 9: the start of a caller. On the prolonged left side the labels of the rim are arcs whose ends are equal to `length + 2` or far from it (`tops_start_left`): the active slot is the source, and the source is 0 or far from all ends of arcs. The same on the right side, if the source is not 0 (`tops_start_right`).
A fresh terminal reads the rim itself (`rim_whole`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)
open P2180 (Con)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {X : ℕ → List ℕ} {s : F14.Side}

/-- The prolonged sides at the start, on the rim. -/
theorem exta_start {x : PalmSample} {B : List ℕ} {z} (R : Rim x n B z) {S : List (ℕ × ℕ)} (k d : ℤ) :
    (ExtA z.frame .right S k d ↔ (((Rel B S (targetAt x n + k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .right + 2) ∨
      ((Rel B S (targetAt x n - rimLen x n + k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .right + 2) ∧
    (ExtA z.frame .left S k d ↔ (((Rel B S (targetAt x n - k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .left + 2) ∨
      ((Rel B S (targetAt x n + rimLen x n - k) d) ∧ 0 ≤ k) ∧ k < sideLen x n 0 .left + 2) := by
  have hN := R.len
  have hT := R.target
  have hS := R.source
  have hg := R.tgt
  have hp := R.per
  have no : ∀ {y : ℤ}, (y < 0 ∨ rimLen x n ≤ y) → ¬ Rel B S y d := fun {y} hy h => by have := rel_nonneg h; omega
  have ha : Has S z.frame.active d ↔ Rel B S (sourceAt x n) d := by
    obtain ⟨h1, h2, h3⟩ := hS
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
    rw [ha] at h3 ⊢
    rw [Int.toNat_natCast] at h3
    rw [rel_nat]
    constructor
    · exact fun h => ⟨_, h3, h⟩
    · rintro ⟨v, h4, h5⟩; cases h3.symm.trans h4; exact h5
  have e : ∀ s, sideLen x n 0 s = (z.frame.sideList s).length := fun s => sideLen_eq R.state s
  unfold ExtA
  rw [(ext_start R k d).1, (ext_start R k d).2, ← e, ← e, ha]
  constructor
  · by_cases h0 : k = sideLen x n 0 .right + 1
    · have h1 : sourceAt x n = targetAt x n + k ∨ sourceAt x n = targetAt x n - rimLen x n + k := by omega
      constructor
      · rintro ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩)
        · omega
        · omega
        · rcases h1 with h1 | h1 <;> rw [h1] at h
          · exact .inl ⟨⟨h, by omega⟩, by omega⟩
          · exact .inr ⟨⟨h, by omega⟩, by omega⟩
      · refine fun h => .inr ⟨h0, ?_⟩
        rcases h with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> have := rel_nonneg h
        · rcases h1 with h1 | h1
          · rwa [h1]
          · omega
        · rcases h1 with h1 | h1
          · omega
          · rwa [h1]
    · simp only [h0, false_and, or_false]
      have h1 : k < (sideLen x n 0 .right : ℤ) + 2 ↔ k < (sideLen x n 0 .right : ℤ) + 1 := by omega
      rw [h1]
  · by_cases h0 : k = sideLen x n 0 .left + 1
    · have h1 : sourceAt x n = targetAt x n - k ∨ sourceAt x n = targetAt x n + rimLen x n - k := by omega
      constructor
      · rintro ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩)
        · omega
        · omega
        · rcases h1 with h1 | h1 <;> rw [h1] at h
          · exact .inl ⟨⟨h, by omega⟩, by omega⟩
          · exact .inr ⟨⟨h, by omega⟩, by omega⟩
      · refine fun h => .inr ⟨h0, ?_⟩
        rcases h with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> have := rel_nonneg h
        · rcases h1 with h1 | h1
          · rwa [h1]
          · omega
        · rcases h1 with h1 | h1
          · omega
          · rwa [h1]
    · simp only [h0, false_and, or_false]
      have h1 : k < (sideLen x n 0 .left : ℤ) + 2 ↔ k < (sideLen x n 0 .left : ℤ) + 1 := by omega
      rw [h1]

variable (E : Gem p ω h m)
include E

/-- What has to be known of the two ends. -/
theorem qt_mk (hn : Here p ω n) {a b : ℕ → ℤ} (c1 : Clear p.scale fun j => b j - a j) (c2 : Clear p.scale b) (c3 : Clear p.scale fun j => lw p ω h m n s .start .start j + 2 - a j)
    (c4 : Clear p.scale fun j => lw p ω h m n s .start .start j + 2 - b j)
    (c5 : ∀ v, Wn p ω h m n .start v → (∀ᶠ j in atTop, stp p ω h m n .start j < stp p ω h m n v j) → Clear p.scale fun j => b j - lw p ω h m n s .start v j - 1) :
    QT p ω h m n s .start (fun j => max (a j) 0) fun j => min (b j) (lw p ω h m n s .start .start j + 2) := by
  have P := E.gen.scale
  have S0 : Wn p ω h m n .start .start := .one .start
  have y2 := lw_top E.gen hn s S0 2
  refine ⟨?_, c2.min P y2, fun v V hv => ?_, ?_, .of_forall fun j => min_le_right _ _⟩
  · exact ((c1.min P c2).min P (c3.min P y2)).congr (.of_forall fun j => by omega)
  · refine ((c5 v V hv).min P (clear_succ P (lows_clear (s := s) E.gen hn S0 V) ((first_ne E hn .start V.lst trivial hv s).mono fun j hj => by omega))).congr (.of_forall fun j => by omega)
  · exact (clear_max P c4 (clear_const le_rfl)).congr (.of_forall fun j => by omega)

omit E in
theorem rel_some {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {k d : ℤ} (hc : mosaicCaller (p.finite j ω) n = some c) :
      ((∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel c.disk.boundary (S j) k d) := by
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩

omit E in
theorem rims (A : Ringed p ω h m X S n) : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ z.disk = c.disk ∧ Rim (p.finite j ω) n c.disk.boundary z := by
  filter_upwards [A.rimmed.rim.live] with j ⟨c, h1, h2, h3⟩
  obtain ⟨z, R, hd⟩ := rim_of h1 h2
  exact ⟨c, z, h1, h2, R.state, hd, R⟩

/-- If a least length up to a strictly later cut were the first length ... -/
theorem not_first (hn : Here p ω n) {v : MosaicTime} (V : Wn p ω h m n .start v) (hv : ∀ᶠ j in atTop, stp p ω h m n .start j < stp p ω h m n v j) (s : F14.Side) :
    ¬ ∀ᶠ j in atTop, lw p ω h m n s .start v j = lw p ω h m n s .start .start j := fun he => by
  obtain ⟨j, h1, h2⟩ := (he.and (first_ne E hn .start V.lst trivial hv s)).exists
  exact h2 h1

/-- **The left side at the start.** -/
theorem tops_start_left (A : Ringed p ω h m X S n) : Tops p ω h m S n .left .start := by
  have P := E.gen.scale
  have hn : Here p ω n := A.rimmed.rim.here
  obtain ⟨τ, hτ, a⟩ := A.arcs
  have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.bwd (Q' := QT p ω h m n .left .start) (u := fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
    (w := fun j => lw p ω h m n .left .start .start j + 2) fun lo hi ⟨n₁, H, q⟩ => by
      have C₁ := cls0 E.gen n₁
      have kN : K0 p ω h m n₁ fun j => ε * rimLen (p.finite j ω) n := (H.rim E.gen.site.ready).zsmul ε
      obtain ⟨r, hr⟩ := start_ev E.gen H
      have r0 : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → r = 0 := fun h0 => by obtain ⟨j, h1, h2⟩ := (h0.and hr).exists; exact h2.2.2.2.2 h1
      refine qt_mk E hn (q.base.len.congr (.of_forall fun j => by ring)) ?_ ?_ ?_ fun v V hv => ?_
      · exact (gT E.gen H (C₁.addc (C₁.sub q.base.klo kN) (-1))).1.congr (.of_forall fun j => by ring)
      · refine (src_two E H q.base.khi (r - ε) 0 fun hs => ?_).congr (hr.mono fun j hj => by rw [hj.1]; ring)
        rcases hε with rfl | rfl
        · exact q.base.top.congr (.of_forall fun j => by rw [r0 hs]; ring)
        · exact .inl (q.base.hiN.mono fun j hj => by rw [r0 hs]; linarith)
      · refine (src_two E H q.base.klo (r - ε) 0 fun hs => ?_).congr (hr.mono fun j hj => by rw [hj.1]; ring)
        rcases hε with rfl | rfl
        · exact q.low.congr (.of_forall fun j => by rw [r0 hs]; ring)
        · exact .inl (by filter_upwards [q.base.hiN, q.ne] with j hj hj'; rw [r0 hs]; linarith)
      · exact (gL E.gen H V (not_first E hn V hv .left) (C₁.sub kN q.base.klo) (-1)).2.congr (.of_forall fun j => by ring)
  refine ⟨-τ, by omega, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
  filter_upwards [rims A] with j ⟨c, z, h1, _, h2, _, R⟩ k d
  rw [AtS.iff h2, (exta_start R k d).2, rel_some h1, rel_some h1, lw_len, zero_mul, one_mul, add_zero]
  rfl

/-- **The right side at the start**, if the source is not 0. -/
theorem tops_start_right (A : Ringed p ω h m X S n) (h0 : ¬ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) : Tops p ω h m S n .right .start := by
  have P := E.gen.scale
  have hn : Here p ω n := A.rimmed.rim.here
  obtain ⟨τ, hτ, a⟩ := A.arcs
  have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.fwd (Q' := QT p ω h m n .right .start) (u := fun j => targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
    (w := fun j => lw p ω h m n .right .start .start j + 2) fun lo hi ⟨n₁, H, q⟩ => by
      have C₁ := cls0 E.gen n₁
      have kN : K0 p ω h m n₁ fun j => ε * rimLen (p.finite j ω) n := (H.rim E.gen.site.ready).zsmul ε
      obtain ⟨r, hr⟩ := start_ev E.gen H
      refine qt_mk E hn (q.base.len.congr (.of_forall fun j => by ring)) ?_ ?_ ?_ fun v V hv => ?_
      · exact (gT E.gen H (C₁.add q.base.khi kN)).2.congr (.of_forall fun j => by ring)
      · exact (src_two' E H q.base.klo (1 - r - ε) 1 fun hs => (h0 hs).elim).congr (hr.mono fun j hj => by rw [hj.1]; linear_combination hj.2.1)
      · exact (src_two' E H q.base.khi (1 - r - ε) 1 fun hs => (h0 hs).elim).congr (hr.mono fun j hj => by rw [hj.1]; linear_combination hj.2.1)
      · exact (gL E.gen H V (not_first E hn V hv .right) (C₁.addc (C₁.add q.base.khi kN) (-1)) 1).2.congr (.of_forall fun j => by ring)
  refine ⟨τ, hτ, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
  filter_upwards [rims A] with j ⟨c, z, h1, _, h2, _, R⟩ k d
  rw [AtS.iff h2, (exta_start R k d).1, rel_some h1, rel_some h1, lw_len, zero_mul, one_mul, sub_zero]
  rfl

omit E in
/-- **A fresh terminal at the start** reads the rim. -/
theorem rim_whole {T : ℕ → List (ℕ × ℕ)} (A : Ringed p ω h m X S n) (hI : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → T j = c.disk.boundary.zipIdx) : Whole p.scale S T := by
  obtain ⟨τ, hτ, L, h1, h2⟩ := A.arcs
  refine ⟨τ, hτ, L, fun a ha => ?_, ?_⟩
  · obtain ⟨n₁, H, q⟩ := h1 a ha
    exact ⟨q.base.len, q.low⟩
  · filter_upwards [h2, hI, rims A] with j k1 k2 ⟨c, z, h3, _⟩ b d
    rw [← k1, rel_some h3, k2 c h3]
    constructor
    · rintro ⟨d', b', ⟨v, k3, k4⟩, rfl, rfl⟩
      exact ⟨b', v, d', rfl, rfl, List.mem_zipIdx_iff_getElem?.1 k4, k3⟩
    · rintro ⟨q, v, e, rfl, rfl, k3, k4⟩
      exact ⟨e, q, ⟨v, k4, List.mem_zipIdx_iff_getElem?.2 k3⟩, rfl, rfl⟩

end CriticalFK.P2256
