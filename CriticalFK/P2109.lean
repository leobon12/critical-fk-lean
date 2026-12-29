import CriticalFK.P2109One

/-! P2109: **`Gap4_of : P2063.Gap4`**, the rim of a child inside of a ring of the root caller follows the aperture of its jump. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P2109
open I01 P1491 S48 S08 P2011 P2063

/-- The rank of an inner base is near to the rank of its outer base. -/
theorem slice_rank {s : F14.Side} {runs : List ℕ} {δ : ℝ}
    (h : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < δ)
    {S r : ℕ} (hr : r < runs.length) (h1 : ((P490.ord s runs).take r).sum ≤ S) (h2 : S < ((P490.ord s runs).take (r + 1)).sum) : |(S : ℝ) - r| < δ + 1 := by
  have key : ∀ q ≤ runs.length, |(((P490.ord s runs).take q).sum : ℝ) - q| < δ := fun q hq => by
    cases s with
    | left => simpa [P490.ord] using h 0 q (Nat.zero_le _) hq
    | right =>
      have h3 := h (runs.length - q) runs.length (by omega) le_rfl
      rw [List.take_of_length_le (by simp), Nat.cast_sub hq] at h3
      have e : ((P490.ord .right runs).take q).sum = (runs.drop (runs.length - q)).sum := by
        simp only [P490.ord, reduceCtorEq, ite_false]
        rw [List.take_reverse, List.sum_reverse]
      rw [e]
      convert h3 using 2; ring
  have h3 := abs_lt.1 (key r hr.le)
  have h4 := abs_lt.1 (key (r + 1) hr)
  have h5 : (((P490.ord s runs).take r).sum : ℝ) ≤ S := by exact_mod_cast h1
  have h6 : (S : ℝ) < ((P490.ord s runs).take (r + 1)).sum := by exact_mod_cast h2
  rw [Nat.cast_add_one] at h4
  rw [abs_lt]; constructor <;> linarith

/-- The heights of the slots. `L, B` side length and left limit, `g` size of the jump, all in the unit `K`. -/
theorem height_near {s : F14.Side} {runs : List ℕ} {y₀ y : SideLengths} (hy : y.get s + 2 = y₀.get s + runs.length) {K C S r m : ℕ} (hK : 0 < (K : ℝ))
    (hS : S < C) (hm : m + 1 = max r 2) (hm' : m + 1 < runs.length) {δ ε B g : ℝ} (hr : |(S : ℝ) - r| < δ + 1) (hC : |(C : ℝ) / K - g| < ε)
    (hB : |(y₀.get s : ℝ) / K - B| < ε) (hg : |((runs.length : ℝ) - 2) / K - g| < ε) :
    |(newHeight s runs y m : ℝ) / K - (B + (if s = .left then 1 - (S : ℝ) / C else (S : ℝ) / C) * g)| < 3 * ε + (δ + 4) / K := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (Nat.zero_le _).trans_lt hS
  have hS' : (S : ℝ) < C := by exact_mod_cast hS
  -- the inner number in both units
  have e1 : |(S : ℝ) / K - (S : ℝ) / C * g| ≤ ε := by
    have e : (S : ℝ) / K - (S : ℝ) / C * g = (S : ℝ) / C * ((C : ℝ) / K - g) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc (S : ℝ) / C * |(C : ℝ) / K - g| ≤ 1 * |(C : ℝ) / K - g| := mul_le_mul_of_nonneg_right ((div_le_one hC0).2 hS'.le) (abs_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hC.le
  have h1 : (r : ℝ) ≤ m + 1 ∧ (m : ℝ) + 1 ≤ r + 2 := by constructor <;> exact_mod_cast (by omega)
  have e2 : |((m : ℝ) - S) / K| ≤ (δ + 2) / K := by
    rw [abs_div, abs_of_pos hK]
    refine div_le_div_of_nonneg_right ?_ hK.le
    have := abs_lt.1 hr
    rw [abs_le]; constructor <;> linarith
  have e3 : (δ + 4) / K = (δ + 2) / K + 2 / K := by ring
  have e4 : (0:ℝ) < 1 / K := by positivity
  have e5 : (2:ℝ) / K = 2 * (1 / K) := by ring
  have k1 := abs_le.1 e1
  have k2 := abs_le.1 e2
  have k3 := abs_lt.1 hB
  have k4 := abs_lt.1 hg
  have hy' : (y.get s : ℝ) + 2 = y₀.get s + runs.length := by exact_mod_cast hy
  cases s with
  | left =>
    have hn : (newHeight .left runs y m : ℝ) = y₀.get .left + (runs.length - 2) + 1 - m := by
      have : newHeight .left runs y m + m = y.get .left + 1 := by simp only [newHeight, ite_true, SideLengths.get] at hy ⊢; omega
      have : (newHeight .left runs y m : ℝ) + m = y.get .left + 1 := by exact_mod_cast this
      linarith
    have e : (newHeight .left runs y m : ℝ) / K = (y₀.get .left : ℝ) / K + ((runs.length : ℝ) - 2) / K + 1 / K - (((m : ℝ) - S) / K + (S : ℝ) / K) := by
      rw [hn]; ring
    rw [e, ite_eq_left rfl, abs_lt]
    constructor <;> linarith
  | right =>
    have hn : (newHeight .right runs y m : ℝ) = y₀.get .right + m := by
      have : newHeight .right runs y m = y₀.get .right + m := by simp only [newHeight, reduceCtorEq, ite_false, SideLengths.get] at hy ⊢; omega
      exact_mod_cast this
    have e : (newHeight .right runs y m : ℝ) / K = (y₀.get .right : ℝ) / K + (((m : ℝ) - S) / K + (S : ℝ) / K) := by
      rw [hn]; ring
    rw [e, ite_eq_right (by simp), abs_lt]
    constructor <;> linarith

/-- The point of the aperture at the number `S` is the one of the slot `l`. -/
theorem same_point {c : S05.PinchDisk S05.D} (hJ : S07.JordanJump c) (hc : c.positive = true) {s : F14.Side} (hs : S07.toBool (continuumSide s) = c.side)
    {C l S : ℕ} (hS : S < C) (hl : l = (C - S) % C) :
    c.image ((if s = .left then 1 - (S : ℝ) / C else (S : ℝ) / C) * c.perimeter) =
      c.image ((if forward c then (l : ℝ) / C else 1 - (l : ℝ) / C) * c.perimeter) := by
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hf : forward c = decide (s = .left) := by
    unfold forward; rw [hc, ← hs]; cases s <;> rfl
  rw [hf]
  rcases Nat.eq_zero_or_pos S with rfl | h0
  · obtain rfl : l = 0 := by simpa using hl
    cases s <;> simp [hJ.2.2.1]
  · rw [Nat.mod_eq_of_lt (by omega)] at hl
    have : (l : ℝ) / C = 1 - (S : ℝ) / C := by rw [hl, Nat.cast_sub hS.le]; field_simp
    rw [this]
    cases s <;> simp

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- The label of a new slot is near to the point of the aperture with the number `l`. -/
theorem label_slot {β : S07.Branch S05.D} {c : S05.PinchDisk S05.D} {a : S07.Side} (hb : S09.LabelInput β) (hJ : P489.IsJ β c a) (hpos : c.positive = true) {η₂ δ : ℝ}
    (u : ∀ (s : ℝ≥0) (p : Bool) (k h : ℝ), 0 ≤ h → h ≤ S09.stateHeight (S07.branchPath β) a c.time true → (s : ℝ≥0∞) < (S07.branchPath β).1 →
      (p = false → 0 < s) → 0 ≤ k → k ≤ S09.stateHeight (S07.branchPath β) a s p → |(s : ℝ) - c.time| < η₂ →
      |S09.stateHeight (S07.branchPath β) a s p - S09.stateHeight (S07.branchPath β) a c.time true| < η₂ → |k - h| < η₂ →
        dist (S09.Bstate β a s p k) (S09.Bstate β a c.time true h) < δ)
    {s : F14.Side} (hs : continuumSide s = a) {C l N : ℕ} (hN : N < C) (hl : l = (C - N) % C) {t : ℝ≥0} {post : Bool} {h' η θ Y Q : ℝ} (hη : 8 * η < η₂)
    (t1 : (t : ℝ≥0∞) < (S07.branchPath β).1) (t2 : post = false → 0 < t) (t3 : 0 ≤ h') (t4 : h' ≤ S09.stateHeight (S07.branchPath β) a t post)
    (e1 : |θ - t| < η) (e2 : |θ - c.time| < η) (e3 : |Y - S09.stateHeight (S07.branchPath β) a t post| < η)
    (e4 : |Y - S07.sidePath (S07.branchPath β) a c.time| < 2 * η) (e5 : |Q - h'| < η)
    (e6 : |Q - (S07.sideLeft (S07.branchPath β) a c.time + (if s = .left then 1 - (N : ℝ) / C else (N : ℝ) / C) * c.perimeter)| < 5 * η) :
    dist (S09.Bstate β a t post h') (c.image ((if forward c then (l : ℝ) / C else 1 - (l : ℝ) / C) * c.perimeter)) < δ := by
  have hper : 0 < c.perimeter := hJ.jordan.1
  have p1 := (hJ.posi hpos).1
  have hlow := P183.sideLeft_nonneg hb.1 a c.time
  have hη0 : 0 < η := (abs_nonneg _).trans_lt e1
  rw [← same_point hJ.jordan hpos (by rw [hs]; exact hJ.side) hN hl]
  have hC0 : (0:ℝ) < C := by exact_mod_cast (Nat.zero_le _).trans_lt hN
  have h1 : 0 ≤ (N : ℝ) / C := by positivity
  have h2 : (N : ℝ) / C ≤ 1 := (div_le_one hC0).2 (by exact_mod_cast hN.le)
  have hf : 0 ≤ (if s = .left then 1 - (N : ℝ) / C else (N : ℝ) / C) ∧ (if s = .left then 1 - (N : ℝ) / C else (N : ℝ) / C) ≤ 1 := by
    split_ifs <;> constructor <;> linarith
  revert e6 hf
  generalize (if s = .left then 1 - (N : ℝ) / C else (N : ℝ) / C) = f
  intro e6 hf
  have x1 : S07.sideLeft (S07.branchPath β) a c.time ≤ S07.sideLeft (S07.branchPath β) a c.time + f * c.perimeter := by nlinarith [hf.1]
  have x2 : S07.sideLeft (S07.branchPath β) a c.time + f * c.perimeter ≤ S07.sidePath (S07.branchPath β) a c.time := by nlinarith [hf.2]
  have near : ∀ {A B D b₁ b₂ : ℝ}, |A - B| < b₁ → |A - D| < b₂ → b₁ + b₂ ≤ 8 * η → |B - D| < η₂ := fun {A B D b₁ b₂} k1 k2 k3 => by
    rw [abs_sub_comm] at k1
    linarith [abs_sub_le B A D]
  have h3 := u t post h' _ (hlow.trans x1) x2 t1 t2 t3 t4 (near e1 e2 (by linarith)) (near e3 e4 (by linarith)) (near e5 e6 (by linarith))
  rwa [P489.state_pos' hb hJ hpos x1 x2, add_sub_cancel_left] at h3

/-- The step of a positive jump exposes a ring. -/
theorem ring_step {st : F14.Step} {g K : ℝ} (hg : 0 < g) (hK : 4 / g < K) (h1 : SignType.sign (st.increment : ℝ) = SignType.sign g)
    (h2 : |(st.increment : ℝ) / K - g| < g / 2) : ∃ s runs, st = .face s runs ∧ 3 ≤ runs.length ∧ ((F14.Step.face s runs).increment : ℝ) = (runs.length : ℝ) - 2 := by
  have hK0 : 0 < K := lt_trans (by positivity) hK
  rw [sign_pos hg, sign_eq_one_iff] at h1
  cases st with
  | bridge s j =>
    exfalso
    have : ((F14.Step.bridge s j).increment : ℝ) = -(j : ℝ) - 2 := by simp [F14.Step.increment]
    rw [this] at h1
    linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg _]
  | face s runs =>
    have e : ((F14.Step.face s runs).increment : ℝ) = (runs.length : ℝ) - 2 := by simp [F14.Step.increment]
    refine ⟨s, runs, rfl, ?_, e⟩
    rw [e] at h1
    have : (2:ℝ) < runs.length := by linarith
    exact_mod_cast this

/-- What is known of one sample gives the place of every slot. -/
theorem kid_place {zz : Bool → Z} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere} {x : PalmSample} {w : P191.CutCode × (Bool → Seeds)} {η : ℝ}
    {H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : P660.Term Φ (Both Φ) zz E (x, w) η H) (hη : 0 < η) (red : Bool)
    (hp : 0 < (codeDisk w.1 red).1) {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : finiteCaller x (sideAddress red []) = some c) {n : ℕ} (hn : (n : ℝ) < 1 / η)
    {σ : ℕ} {ev} (hev : (callerTrace x.2.1 c)[σ]? = some ev) {c' : S05.PinchDisk S05.D} {a : S07.Side} (hb : S09.LabelInput (T.branch (Φ.node (zz red) [])))
    (hJ : P489.IsJ (T.branch (Φ.node (zz red) [])) c' a) (hpos : c'.positive = true) {η₂ δ ε₃ δ₃ : ℝ}
    (u : ∀ (s : ℝ≥0) (p : Bool) (k h : ℝ), 0 ≤ h → h ≤ S09.stateHeight (Φ.path (zz red) []) a c'.time true → (s : ℝ≥0∞) < (Φ.path (zz red) []).1 →
      (p = false → 0 < s) → 0 ≤ k → k ≤ S09.stateHeight (Φ.path (zz red) []) a s p → |(s : ℝ) - c'.time| < η₂ →
      |S09.stateHeight (Φ.path (zz red) []) a s p - S09.stateHeight (Φ.path (zz red) []) a c'.time true| < η₂ → |k - h| < η₂ →
        dist (S09.Bstate (T.branch (Φ.node (zz red) [])) a s p k) (S09.Bstate (T.branch (Φ.node (zz red) [])) a c'.time true h) < δ)
    (hη₂ : 8 * η < η₂) (hτ : 2 * η < (Φ.path (zz red) []).1.toReal - c'.time) (h3 : ε₃ ≤ η) (h3' : ε₃ ≤ c'.perimeter / 2)
    (w1 : 0 < F05.peelingTime c.disk.filling.1) (w2 : 3 ≤ P1172.modulus Φ (zz red) [] n * c.disk.filling.1) (w3 : 4 / c'.perimeter < c.disk.filling.1)
    (w4 : (δ₃ + 4) / c.disk.filling.1 < 2 * η)
    (hS : ∀ (u : ℕ) (s : F14.Side) (runs : List ℕ), (callerSteps x.2.1 c)[u]? = some (F14.Step.face s runs) → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
      |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < δ₃)
    (hA : JumpAt ε₃ c.disk.filling.1 (callerSplit x.2.1 c) (callerSteps x.2.1 c) σ (Φ.path (zz red) []) c'.time a) :
    ∀ l < ev.child.filling.1, ∀ p ∈ ev.child.slotTrace l, ∃ p₁ z, dist (H p) (E red p₁) < 3 * η ∧ dist p₁ (OnePoint.some z) < 7 * η + 1 / ((n : ℝ) + 1) ∧
      dist z (c'.image ((if forward c' then (l : ℝ) / ev.child.filling.1 else 1 - (l : ℝ) / ev.child.filling.1) * c'.perimeter)) < δ := by
  have hper : 0 < c'.perimeter := hJ.jordan.1
  have hK : (0:ℝ) < c.disk.filling.1 := lt_trans (by positivity) w3
  have hjump : S07.sideJump (Φ.path (zz red) []) a c'.time = c'.perimeter := (hJ.posi hpos).1.symm
  have hside : S07.sidePath (Φ.path (zz red) []) a c'.time = S07.sideLeft (Φ.path (zz red) []) a c'.time + c'.perimeter := by
    have : c'.perimeter = S07.sidePath (Φ.path (zz red) []) a c'.time - S07.sideLeft (Φ.path (zz red) []) a c'.time := (hJ.posi hpos).1
    linarith
  obtain ⟨st, b, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hA
  rw [hjump] at s7 s9 s10
  rw [abs_of_pos hper] at s10
  obtain ⟨s, runs, rfl, hk, hinc⟩ := ring_step hper w3 s7 (s9.trans_le h3')
  rw [hinc] at s9
  replace s6 : continuumSide s = a := s6
  replace s11 : |(b.get s : ℝ) / c.disk.filling.1 - S07.sideLeft (Φ.path (zz red) []) a c'.time| < ε₃ := s11
  have hst : ev.step = .face s runs := by
    have h4 : ((callerTrace x.2.1 c).map (·.step))[σ]? = some ev.step := by rw [List.getElem?_map, hev]; rfl
    exact Option.some.inj (h4.symm.trans s4)
  have hθ : stepTime c.disk.filling.1 σ = ((σ + 1 : ℕ) : ℝ) / F05.peelingTime c.disk.filling.1 := by unfold stepTime; push_cast; rfl
  rw [hθ] at s8
  obtain ⟨y₀, y, z1, z2, z3⟩ := kid_one h hη red hp hc hn hev hst hk w2 (by rw [← div_le_iff₀ w1]; linarith [(abs_lt.1 s8).2])
  obtain rfl := Option.some.inj (z1.symm.trans s5)
  have hchild : ev.child.filling.1 = (F14.Step.face s runs).child := by
    obtain ⟨D, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
    obtain ⟨z, -, hz, -⟩ := state_piece (P1350.finite_valid _ _ hc) hr hev
    exact (P1343.event_face hz hst).2.1.symm
  rw [← hchild] at s10
  have q0 : (y.get s : ℝ) / c.disk.filling.1 = (y₀.get s : ℝ) / c.disk.filling.1 + ((runs.length : ℝ) - 2) / c.disk.filling.1 := by
    have : (y.get s : ℝ) + 2 = y₀.get s + runs.length := by exact_mod_cast z2
    rw [← add_div]; congr 1; linarith
  have q1 : |(y.get s : ℝ) / c.disk.filling.1 - S07.sidePath (Φ.path (zz red) []) a c'.time| < 2 * η := by
    rw [q0, hside]
    have := abs_lt.1 s9; have := abs_lt.1 s11
    rw [abs_lt]; constructor <;> linarith
  intro l hl p hpl
  obtain ⟨N, r, m, ⟨n1, n2, n3, n4, n5, n6, n7⟩, t, post, h', t1, t2, t3, t4, t5, t6, t7, p₁, t8, t9⟩ := z3 l hl p hpl
  have hh := height_near z2 hK n2 n4 n5 (slice_rank (hS _ s runs s4) n3 n6 n7) s10 s11 s9
  rw [s6] at t4 t7 t9
  exact ⟨p₁, _, t8, t9, label_slot hb hJ hpos u s6 n2 n1 hη₂ t1 t2 t3 t4 t5 (s8.trans_le h3) t7 q1 t6 (hh.trans (by linarith))⟩

/-- **The rim of a child inside of a ring**, for every regular pair of fans. -/
theorem kidRim_of (S : Coupled Φ q) (red : Bool) (hN : Nice Φ q) (hS : S.Slices red) {i : ℕ} {c' : S05.PinchDisk S05.D}
    (hc : (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c') (hpos : c'.positive = true) {σ : ℕ → ℕ} (hσ : S.StepAt red i c' σ) :
    S.KidRim red i c' := by
  intro ε hε
  have hg := hN.step red []
  obtain ⟨a, -, hJ⟩ := P489.exists_isJ hg hc
  have hb : S09.LabelInput (T.branch (Φ.node (q.2 red) [])) := hg.2.2.1
  have hE : P488.Ends (S07.branchPath (T.branch (Φ.node (q.2 red) []))) := ⟨hb.1.1, hb.1.2.1, hb.1.2.2.1⟩
  have hper : 0 < c'.perimeter := hJ.jordan.1
  set v := S07.branchPath (T.branch (Φ.node (q.2 red) [])) with hv
  set τ := v.1.toReal with hτ
  have ht₀ : (c'.time : ℝ) < τ := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hE.2.1.ne).2 hJ.jump.2.1
    simpa using this
  have hq0 := S.run.pos
  -- the constants
  obtain ⟨δ₁, hδ₁, u1⟩ := P660.uniform (f := S.E red) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ₁ / 4 by positivity)
  obtain ⟨η₂, hη₂, u2⟩ := label_unif hb (a := a) (post := true) hJ.jump.2.1 (by simp) (show 0 < δ₁ / 16 by positivity)
  have hs0 : 0 < P1172.modulus Φ (q.2 red) [] n := P1172.mod_pos Φ _ [] [] n
  obtain ⟨η, hη, hlt⟩ := exists_between (show 0 < min (min (ε / 6) (δ₁ / 28)) (min (η₂ / 8) (min ((τ - c'.time) / 4) (1 / ((n : ℝ) + 1)))) by
    have : 0 < (τ - c'.time) / 4 := by linarith
    positivity)
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨m1, m2⟩, m3, m4, m5⟩ := hlt
  have m5' : (n : ℝ) < 1 / η := by
    rw [lt_div_iff₀ (by positivity)] at m5
    rw [lt_div_iff₀ hη]; nlinarith
  obtain ⟨-, -, w, hw, hT⟩ := S.run.frames
  have hroot : ∀ᶠ j in atTop, ∃ c, IsRoot (S.x j) red c ∧ q.1 / 2 * S.P j < c.disk.filling.1 := by
    filter_upwards [(S.run.placed (q.1 / 2) (half_pos hq0)).2 red []] with j ⟨d, h1, h2⟩
    refine ⟨d, h1, ?_⟩
    have h3 := (abs_lt.1 h2.1).1
    rw [show Φ.size (q.2 red) [] = 1 from rfl, mul_one] at h3
    rw [← lt_div_iff₀ (S.pos j)]; linarith
  have hcode : ∀ᶠ j in atTop, 0 < (codeDisk (w j).1 red).1 := by
    filter_upwards [(hw red).eventually (lt_mem_nhds hq0)] with j h3
    by_contra h
    rw [show (codeDisk (w j).1 red).1 = 0 by omega, Nat.cast_zero, zero_div] at h3
    exact lt_irrefl _ h3
  -- large perimeters
  have hclock : ∀ᶠ K : ℝ in atTop, 0 < F05.peelingTime K ∧ 3 ≤ P1172.modulus Φ (q.2 red) [] n * K ∧ 4 / c'.perimeter < K ∧ 4 / K < η := by
    filter_upwards [P873.peelingTime_atTop.eventually_gt_atTop 0, (tendsto_id.const_mul_atTop hs0).eventually_ge_atTop 3, eventually_gt_atTop (4 / c'.perimeter),
      eventually_gt_atTop (4 / η), eventually_gt_atTop 0] with K h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, ?_⟩
    rw [div_lt_iff₀ hη] at h4
    rw [div_lt_iff₀ h5]; linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hclock
  set ε₃ := min η (c'.perimeter / 2) with hε₃
  have h3pos : 0 < ε₃ := lt_min hη (half_pos hper)
  have h3a : ε₃ ≤ η := min_le_left _ _
  have h3b : ε₃ ≤ c'.perimeter / 2 := min_le_right _ _
  filter_upwards [hroot, hcode, hT η hη, hσ ε₃ h3pos, hS (η * (q.1 / 2)) (by positivity), (S.scale.const_mul_atTop (half_pos hq0)).eventually_ge_atTop K₀,
    (S.scale.const_mul_atTop (half_pos hq0)).eventually_gt_atTop 0] with j ⟨c, r1, r2⟩ r3 r4 r5 r6 r7 r8 d hd l hl p hpl
  obtain ⟨⟨ev, d', s1, s2, s3⟩, a', ha', hA⟩ := r5 c r1
  obtain rfl : d' = d := Option.some.inj (s2.symm.trans hd)
  obtain rfl : a' = a := by
    have := ha'.trans hJ.side.symm
    cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
  obtain ⟨w1, w2, w3, w4⟩ := hK₀ _ (r7.trans r2.le)
  have hK : (0:ℝ) < c.disk.filling.1 := r8.trans r2
  rw [s3] at hl hpl ⊢
  obtain ⟨p₁, z, t8, t9, hlab⟩ := kid_place r4 hη red r3 r1 m5' s1 hb hJ hpos u2 (by linarith) (by change 2 * η < τ - c'.time; linarith) h3a h3b w1 w2 w3 (by
    rw [add_div]
    have : η * (q.1 / 2) * S.P j / c.disk.filling.1 < η := by
      rw [div_lt_iff₀ hK, mul_assoc]; exact mul_lt_mul_of_pos_left r2 hη
    linarith) (r6 c r1) hA l hl p hpl
  revert hlab
  generalize c'.image ((if forward c' then (l : ℝ) / ev.child.filling.1 else 1 - (l : ℝ) / ev.child.filling.1) * c'.perimeter) = y
  intro hlab
  have g1 := P482.dist_coe_le z y
  have g2 := dist_triangle p₁ (OnePoint.some z) (OnePoint.some y)
  have g3 := u1 p₁ (OnePoint.some y) (by linarith)
  exact (dist_triangle _ (S.E red p₁) _).trans_lt (by unfold Coupled.at'; linarith)

/-- **The rim of a child inside of a ring.** -/
theorem Gap4_of : CriticalFK.P2063.Gap4 := by
  intro Ω Z _ _ _ _ T Φ hΦ _
  filter_upwards [nice_ae hΦ] with q h S red hS i c' hc hpos σ hσ
  exact kidRim_of S red h.1 hS hc hpos hσ
end CriticalFK.P2109
#print axioms CriticalFK.P2109.Gap4_of
