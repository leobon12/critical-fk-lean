import CriticalFK.P2023Near

/-! P2023: almost every fan is rich (`fan_rich`): at every node the unit areas of the children near the target are even, and each child with one label has
infinitely many labels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2023
open S48 S07 P660 P1691 P1230

/-- What the law of large numbers and the density of the marks give for one side of a tree. -/
structure Rich (τ : SideTree) : Prop where
  pos : ∀ a, 0 < per τ a ∧ 0 < (P1691.ar τ a).toReal
  many : ∀ a, (∃ j, Here τ a j) → {j | Here τ a j}.Infinite
  even : ∀ a, Even cdfA (τ a) fun k => τ (a ++ [k])
  rel : ∀ a k, Goes τ (a ++ [k]) → ∀ i j, Here τ (a ++ [k]) i → Here τ (a ++ [k]) j → ∃ n : ℤ,
    (lab τ (a ++ [k]) i - lab τ (a ++ [k]) j) * per τ (a ++ [k]) - (lab τ a i - lab τ a j) * per τ a = n * per τ a
  close : ∀ a (n : ℕ), ∃ i j, first (τ a) i ∧ Here τ a j ∧ 0 < Int.fract (lab τ a j - lab τ a i) ∧ Int.fract (lab τ a j - lab τ a i) < 1 / ((n : ℝ) + 1)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z} {r : ℝ} {a : List ℕ}

theorem Site.jump (S : Site Φ z) {k : ℕ} {t : ℝ≥0} (hq : jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some (t, .right)) :
    0 < sidePath (Φ.path z a) .right t ∧ P908.lowM (Φ.path z a) .right t = lowest (Φ.path z a) .right t ∧
      (sidePath (Φ.path z a) .right t < lowest (Φ.path z a) .right t → sideJump (Φ.path z a) .right t < 0) := by
  have hv : PathGood (Φ.path z a) := (S.tame.good a).2.1
  have hJ := ((P142.isJumpEnumeration.2 _).1 (t, .right)).2 ⟨_, hq⟩
  have hR : CornerRegular (Φ.path z a) := (S.tame.good a).1.2.2.1.1
  refine ⟨?_, (P908.lowest_eq hv.1 _ hJ.1).symm, fun h => ?_⟩
  · exact (hR.2.2.2.1 t hJ.2.1).2
  · have := hv.2 _ _ hq .right
    unfold sideJump; dsimp only at this; linarith

/-- **The names show the children near the target.** -/
theorem Site.near_eq (S : Site Φ z) (a : List ℕ) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    Near (fanSide Φ r z a) (fun k => fanSide Φ r z (a ++ [k])) δ = Kp (Φ.path z a) δ := by
  obtain ⟨δ₀, h0, h1, hd⟩ := S.dense_own (r := r) a
  have hv : PathGood (Φ.path z a) := (S.tame.good a).2.1
  refine ⟨δ₀, h0, fun δ hδ hδ0 => ?_⟩
  obtain ⟨i, hi, hi1, -⟩ := S.aim (r := r) a
  ext k
  have eB : P908.rankM (Φ.path z a) k = bySize (Φ.path z a) k := (P908.bySize_eq (S.tame.rank a) k).symm
  constructor
  · rintro ⟨hg, ⟨j, hj⟩, hn⟩
    obtain ⟨⟨t, s⟩, q1, q2, q3⟩ := S.kid hg hj
    have h2 := hn i hi j hj
    have hb := S.behind hi q3
    have hs : s = .right := by
      cases s with
      | right => rfl
      | left =>
        have h3 : own Φ z a j < Lft Φ z a := by
          unfold P1232.arc at q2; dsimp only at q2; unfold Lft; linarith [q2.2, hv.1 .left t]
        exact absurd (hb.2 h3) (not_lt.2 (h2.trans (hδ0.le.trans h1.le)))
    subst hs
    obtain ⟨g1, g2, g3⟩ := S.jump q1
    have h3 : own Φ z a j ∈ Ioo (Lft Φ z a + sidePath (Φ.path z a) .right t) (Lft Φ z a + lowest (Φ.path z a) .right t) := q2
    have ej : jumpAt (Φ.path z a) (bySize (Φ.path z a) k) = (t, .right) := by simp [jumpAt, q1]
    have h4 : sidePath (Φ.path z a) .right t < lowest (Φ.path z a) .right t := by linarith [h3.1, h3.2]
    show Cuts _ _ (P908.rankM _ k)
    rw [eB]
    unfold Cuts
    rw [ej]
    refine ⟨by rw [q1]; rfl, rfl, g3 h4, by rw [g2]; exact h4, ?_⟩
    rw [g2]
    by_contra hc
    have h5 : sidePath (Φ.path z a) .right t < δ := by
      have h6 := hb.1 (by linarith [h3.1])
      have h7 : Int.fract (lab (fanSide Φ r z) a j - lab (fanSide Φ r z) a i) ≤ δ := h2
      linarith [h3.1]
    obtain ⟨j', w1, w2⟩ := hd δ (min δ₀ (lowest (Φ.path z a) .right t)) hδ.le (lt_min hδ0 (not_le.1 hc)) (min_le_left _ _)
    have w3 := S.goes_to q1 w1 (show own Φ z a j' ∈ Ioo (Lft Φ z a + sidePath (Φ.path z a) .right t) (Lft Φ z a + lowest (Φ.path z a) .right t) from
      ⟨by linarith [w2.1], w2.2.trans_le (by linarith [min_le_right δ₀ (lowest (Φ.path z a) .right t)])⟩)
    have w4 : Int.fract (lab (fanSide Φ r z) a j' - lab (fanSide Φ r z) a i) ≤ δ := hn i hi j' w3.2
    have w5 := (S.behind hi w1).1 (by linarith [w2.1])
    linarith [w2.1]
  · intro hk
    have hk : Cuts (Φ.path z a) δ (P908.rankM (Φ.path z a) k) := hk
    rw [eB] at hk
    obtain ⟨c1, c2, c3, c4, c5⟩ := hk
    obtain ⟨⟨t, s⟩, q1⟩ := Option.isSome_iff_exists.1 c1
    have ej : jumpAt (Φ.path z a) (bySize (Φ.path z a) k) = (t, s) := by simp [jumpAt, q1]
    rw [ej] at c2 c3 c4 c5
    dsimp only at c2 c3 c4 c5
    subst c2
    obtain ⟨g1, g2, -⟩ := S.jump q1
    rw [g2] at c4 c5
    obtain ⟨j, w1, w2⟩ := hd _ _ g1.le c4 (c5.trans hδ0.le)
    have w3 := S.goes_to q1 w1 (show own Φ z a j ∈ Ioo _ _ from w2)
    refine ⟨w3.1, ⟨j, w3.2⟩, fun i' hi' j' hj' => ?_⟩
    obtain rfl := hi.unique hi'
    obtain ⟨q, e1, e2, e3⟩ := S.kid w3.1 hj'
    cases q1.symm.trans e1
    have e4 : own Φ z a j' ∈ Ioo (Lft Φ z a + sidePath (Φ.path z a) .right t) (Lft Φ z a + lowest (Φ.path z a) .right t) := e2
    have e5 := (S.behind hi e3).1 (by linarith [e4.1])
    change Int.fract (lab (fanSide Φ r z) a j' - lab (fanSide Φ r z) a i) ≤ δ
    rw [e5]; linarith [e4.2]

/-- There are infinitely many of them. -/
theorem Site.near_inf (S : Site Φ z) (a : List ℕ) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → (Kp (Φ.path z a) δ).Infinite := by
  obtain ⟨δ₀, h0, h1, hd⟩ := S.dense_own (r := 1) a
  have hv : PathGood (Φ.path z a) := (S.tame.good a).2.1
  obtain ⟨i, hi, hi1, hi2⟩ := S.aim (r := 1) a
  refine ⟨δ₀, h0, fun δ hδ hδ0 hF => ?_⟩
  -- the child whose arc contains δ
  let B : Set ℕ := {k | ∃ t, jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some (t, .right) ∧
    sidePath (Φ.path z a) .right t < δ ∧ δ < lowest (Φ.path z a) .right t}
  have hB : B.Finite := by
    refine Set.Subsingleton.finite fun k ⟨t, k1, k2, k3⟩ l ⟨u, l1, l2, l3⟩ => ?_
    by_contra hkl
    have hne : ((t, .right) : ℝ≥0 × Side) ≠ (u, .right) := fun e => hkl ((S.tame.spec a).1 ((P142.isJumpEnumeration.2 (Φ.path z a)).2 _ _ (t, .right) k1 (by rw [e]; exact l1)))
    exact P1232.arc_disjoint hv.1 hne (m := Lft Φ z a + δ) (show Lft Φ z a + δ ∈ Ioo (Lft Φ z a + _) (Lft Φ z a + _) from ⟨by linarith, by linarith⟩)
      (show Lft Φ z a + δ ∈ Ioo (Lft Φ z a + _) (Lft Φ z a + _) from ⟨by linarith, by linarith⟩)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k ∈ Kp (Φ.path z a) δ ∪ B, ∀ t, jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some (t, .right) →
      ε < sidePath (Φ.path z a) .right t := by
    refine (eventually_all_finite (hF.union hB)).2 fun k _ => ?_
    cases hq : jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) with
    | none => exact .of_forall fun ε t h => by cases h
    | some q =>
      obtain ⟨t, s⟩ := q
      cases s with
      | left => exact .of_forall fun ε t h => by cases h
      | right =>
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (S.jump hq).1)] with ε hε u hu
        cases hu; exact hε
  obtain ⟨ε, ⟨h2, h3⟩, h4⟩ := ((hev.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))).and self_mem_nhdsWithin).exists
  have h3 : ε < δ := h3
  have h4 : 0 < ε := h4
  obtain ⟨j, w1, w2⟩ := hd 0 ε le_rfl h4 (h3.le.trans hδ0.le)
  have w3 : P1691.Left Φ z a j := ⟨(S.tame.here S.start a j).1 w1, fun e => by
    rw [← hi2] at e; rw [e, hi1] at w2; linarith [w2.1]⟩
  obtain ⟨k, k1, k2⟩ := S.tame.next S.start w3
  obtain ⟨⟨t, s⟩, q1, q2, -⟩ := S.kid (r := 1) ((S.tame.goes S.start _).2 k1) ((S.tame.here S.start _ j).2 k2)
  cases s with
  | left =>
    unfold P1232.arc at q2; dsimp only at q2
    have := hv.1 .left t
    unfold Lft at w2; linarith [q2.2, w2.1]
  | right =>
    have q3 : own Φ z a j ∈ Ioo (Lft Φ z a + sidePath (Φ.path z a) .right t) (Lft Φ z a + lowest (Φ.path z a) .right t) := q2
    have q4 : sidePath (Φ.path z a) .right t < ε := by linarith [q3.1, w2.2]
    obtain ⟨g1, g2, g3⟩ := S.jump q1
    refine absurd (h2 k ?_ t q1) (not_lt.2 q4.le)
    by_cases hc : lowest (Φ.path z a) .right t ≤ δ
    · left
      show Cuts _ _ (P908.rankM _ k)
      rw [← P908.bySize_eq (S.tame.rank a) k]
      have ej : jumpAt (Φ.path z a) (bySize (Φ.path z a) k) = (t, .right) := by simp [jumpAt, q1]
      unfold Cuts
      rw [ej]
      have h5 : sidePath (Φ.path z a) .right t < lowest (Φ.path z a) .right t := by linarith [q3.1, q3.2]
      exact ⟨by rw [q1]; rfl, rfl, g3 h5, by rw [g2]; exact h5, by rw [g2]; exact hc⟩
    · exact .inr ⟨t, q1, q4.trans h3, not_le.1 hc⟩

theorem fan_unit (S : Site Φ z) (hr : 0 < r) (k : ℕ) : unitArea (fun k => fanSide Φ r z (a ++ [k])) k = (T.disk (Φ.node z (a ++ [k]))).totalArea := by
  have h1 : S07.perimeter (Φ.path z (a ++ [k])) 0 = 1 := (S.tame.good _).1.2.2.2.2.2.2.2.1
  have h2 : 0 < Φ.size z (a ++ [k]) := P660.size_pos S.tame.good _ _
  have h3 : 0 < (T.disk (Φ.node z (a ++ [k]))).totalArea := (S.tame.good (a ++ [k])).1.1.2.2.2.1
  change (ENNReal.ofReal ((r * Φ.size z (a ++ [k])) ^ 2 * (T.disk (Φ.node z (a ++ [k]))).totalArea)).toReal /
    (r * Φ.size z (a ++ [k]) * S07.perimeter (Φ.path z (a ++ [k])) 0) ^ 2 = _
  rw [h1, mul_one, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- **One fan is rich.** -/
theorem rich_of (S : Site Φ z) (hL : ∀ (n : ℕ) (a : List ℕ), Lln T (1 / ((n : ℝ) + 1)) a (Φ.node z)) (hr : 0 < r) : Rich (fanSide Φ r z) := by
  refine ⟨fun a => ?_, fun a hj => S.labels hj, fun a => ?_, fun a k hg i j hi hj => S.rel hg hi hj, fun a n => ?_⟩
  · have h1 : S07.perimeter (Φ.path z a) 0 = 1 := (S.tame.good _).1.2.2.2.2.2.2.2.1
    have h2 : 0 < Φ.size z a := P660.size_pos S.tame.good _ _
    have h3 : 0 < (T.disk (Φ.node z a)).totalArea := (S.tame.good a).1.1.2.2.2.1
    refine ⟨?_, ?_⟩
    · change 0 < r * Φ.size z a * S07.perimeter (Φ.path z a) 0
      rw [h1]; positivity
    · change 0 < (ENNReal.ofReal ((r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea)).toReal
      rw [ENNReal.toReal_ofReal (by positivity)]; positivity
  · obtain ⟨δ₁, p1, h1⟩ := S.near_eq (r := r) a
    obtain ⟨δ₂, p2, h2⟩ := S.near_inf a
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min p1 p2)
    refine ⟨N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / (N + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : (0 : ℝ) < 1 / (n + 1) := by positivity
    rw [h1 _ h4 ((h3.trans_lt hN).trans_le (min_le_left _ _))]
    have h5 := h2 _ h4 ((h3.trans_lt hN).trans_le (min_le_right _ _))
    refine ⟨h5, ?_⟩
    have h6 := hL n a h5
    rwa [show unitArea (fun k => fanSide Φ r z (a ++ [k])) = fun k => (T.disk (Φ.node z (a ++ [k]))).totalArea from funext fun k => fan_unit S hr k]
  · obtain ⟨δ₀, h0, h1, hd⟩ := S.dense_own (r := r) a
    obtain ⟨i, hi, hi1, -⟩ := S.aim (r := r) a
    obtain ⟨j, w1, w2⟩ := hd 0 (min δ₀ (1 / ((n : ℝ) + 1))) le_rfl (lt_min h0 (by positivity)) (min_le_left _ _)
    have w3 := (S.behind hi w1).1 (by linarith [w2.1])
    refine ⟨i, j, hi, w1, ?_, ?_⟩
    · rw [w3]; linarith [w2.1]
    · rw [w3]; linarith [w2.2, min_le_right δ₀ (1 / ((n : ℝ) + 1))]

theorem fan_rich [StandardBorelSpace Ω] [StandardBorelSpace Z] (h : IsFan Φ) (h0 : Φ.start = none) : ∀ᵐ z ∂Φ.law, ∀ r : ℝ, 0 < r → Rich (fanSide Φ r z) := by
  filter_upwards [site_ae h h0, lln_ae h] with z S hL r hr using rich_of S hL hr

/-! ### Rich trees are a Borel set -/

theorem measurableSet_rich : MeasurableSet {τ | Rich τ} := by
  have h1 := m_goes
  have h2 := m_here
  have h3 := m_lab
  have hf : ∀ a i, MeasurableSet {τ : SideTree | first (τ a) i} := fun a i =>
    measurableSet_setOfPred.2 ((h2 a i).and (.forall fun j => measurable_const.imp (h2 a j).not))
  have hfr : ∀ a i j, Measurable fun τ : SideTree => Int.fract (lab τ a j - lab τ a i) := fun a i j => measurable_fract.comp ((h3 a j).sub (h3 a i))
  have hK : ∀ a (δ : ℝ) k, MeasurableSet {τ : SideTree | k ∈ Near (τ a) (fun k => τ (a ++ [k])) δ} := fun a δ k =>
    measurableSet_setOfPred.2 ((h1 _).and ((Measurable.exists fun j => h2 _ j).and (.forall fun i => (hf a i).mem.imp (.forall fun j => (h2 _ j).imp
      (measurableSet_le (hfr a i j) measurable_const).mem))))
  have hu : ∀ a k, Measurable fun τ : SideTree => unitArea (fun k => τ (a ++ [k])) k := fun a k => (m_ar _).ennreal_toReal.div ((m_per _).pow_const 2)
  have e : {τ | Rich τ} = {τ | ∀ a, 0 < per τ a ∧ 0 < (P1691.ar τ a).toReal} ∩ ({τ | ∀ a, (∃ j, Here τ a j) → {j | Here τ a j}.Infinite} ∩ ({τ | ∀ a, Even cdfA (τ a) fun k => τ (a ++ [k])} ∩
      ({τ | ∀ a k, Goes τ (a ++ [k]) → ∀ i j, Here τ (a ++ [k]) i → Here τ (a ++ [k]) j → ∃ n : ℤ,
        (lab τ (a ++ [k]) i - lab τ (a ++ [k]) j) * per τ (a ++ [k]) - (lab τ a i - lab τ a j) * per τ a = n * per τ a} ∩
      {τ | ∀ a (n : ℕ), ∃ i j, first (τ a) i ∧ Here τ a j ∧ 0 < Int.fract (lab τ a j - lab τ a i) ∧ Int.fract (lab τ a j - lab τ a i) < 1 / ((n : ℝ) + 1)}))) := by
    ext τ; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [e]
  refine .inter (measurableSet_setOfPred.2 (.forall fun a => (measurableSet_lt measurable_const (m_per a)).mem.and
    (measurableSet_lt measurable_const (m_ar a).ennreal_toReal).mem)) ?_
  refine .inter (measurableSet_setOfPred.2 (.forall fun a => (Measurable.exists fun j => h2 a j).imp ?_)) (.inter (measurableSet_setOfPred.2 (.forall fun a => ?_)) (.inter (measurableSet_setOfPred.2 ?_)
    (measurableSet_setOfPred.2 (.forall fun a => .forall fun n => .exists fun i => .exists fun j => (hf a i).mem.and ((h2 a j).and
      ((measurableSet_lt measurable_const (hfr a i j)).mem.and (measurableSet_lt (hfr a i j) measurable_const).mem))))))
  · exact (measurableSet_inf (K := fun τ : SideTree => {j | Here τ a j}) fun j => measurableSet_setOfPred.2 (h2 a j)).mem
  · unfold Even
    refine .exists fun N => .forall fun n => measurable_const.imp ?_
    exact (measurableSet_inf (K := fun τ : SideTree => Near (τ a) (fun k => τ (a ++ [k])) (1 / ((n : ℝ) + 1))) (hK a _)).mem.and
      (measurableSet_fair (K := fun τ : SideTree => Near (τ a) (fun k => τ (a ++ [k])) (1 / ((n : ℝ) + 1))) (hK a _) (hu a) _).mem
  · refine .forall fun a => .forall fun k => (h1 _).imp (.forall fun i => .forall fun j => (h2 _ i).imp ((h2 _ j).imp (.exists fun n => ?_)))
    exact (measurableSet_eq_fun ((((h3 _ i).sub (h3 _ j)).mul (m_per _)).sub (((h3 _ i).sub (h3 _ j)).mul (m_per _))) (measurable_const.mul (m_per _))).mem

end CriticalFK.P2023
