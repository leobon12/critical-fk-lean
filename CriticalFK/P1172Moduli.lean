import CriticalFK.P1172Defs
import CriticalFK.P489Ball
import CriticalFK.P492Addresses
import CriticalFK.P660Good

/-! P1172: at every regular sample the moduli `nodeS` and `carry` are moduli (deterministic). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1172
open S48

/-- A function of period 1 which is continuous on `[0,1]` has a modulus on the line. -/
theorem periodic_near {f : ℝ → ℂ} (hp : ∀ t, f (t + 1) = f t) (h : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, |a - b| ≤ δ → dist (f a) (f b) ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous h) (ε / 2) (half_pos hε)
  have hper (n : ℤ) (t : ℝ) : f (t - n) = f t := by
    have := (show Function.Periodic f 1 from hp).sub_int_mul_eq n (x := t)
    simpa using this
  have key : ∀ a b, a ≤ b → b - a ≤ min (δ / 2) (1 / 2) → dist (f a) (f b) ≤ ε := by
    intro a b hab hd
    have d1 := hd.trans (min_le_left _ _)
    have d2 := hd.trans (min_le_right _ _)
    have e1 := Int.floor_le a
    have e2 := Int.lt_floor_add_one a
    rw [← hper ⌊a⌋ a, ← hper ⌊a⌋ b]
    by_cases hb : b - ⌊a⌋ ≤ 1
    · refine (h1 _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, hb⟩ ?_).le.trans (by linarith)
      rw [Real.dist_eq, abs_sub_comm, show b - (⌊a⌋ : ℝ) - (a - ⌊a⌋) = b - a by ring, abs_of_nonneg (by linarith)]
      linarith
    · push Not at hb
      have g1 := h1 (a - ⌊a⌋) ⟨by linarith, by linarith⟩ 1 ⟨by norm_num, le_rfl⟩ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      have g2 := h1 0 ⟨le_rfl, by norm_num⟩ (b - ⌊a⌋ - 1) ⟨by linarith, by linarith⟩ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      have e3 : f 1 = f 0 := by simpa using hp 0
      have e4 : f (b - ⌊a⌋ - 1) = f (b - ⌊a⌋) := by simpa using (hp (b - ⌊a⌋ - 1)).symm
      rw [e4, ← e3] at g2
      exact (dist_triangle _ (f 1) _).trans (by linarith)
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun a b hab => ?_⟩
  rcases le_total a b with h2 | h2
  · exact key a b h2 (by rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hab)
  · rw [dist_comm]; exact key b a h2 (by rwa [abs_of_nonneg (by linarith)] at hab)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {ω : Ω}

theorem NodeMod.mono {η s s' : ℝ} (h : s' ≤ s) (H : NodeMod T ω η s) : NodeMod T ω η s' :=
  ⟨fun j t a hj hs => H.1 j t a hj (hs.imp (·.trans h) (·.trans h)), fun t t' ht => H.2.1 t t' (ht.trans h),
    fun j hj u v hu => H.2.2 j hj u v (hu.trans h)⟩

theorem trunk_near (h : StepGeometry (T.step ω)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t t' : ℝ≥0, |(t : ℝ) - t'| ≤ δ → dist (S07.completedTrunk (T.branch ω) t) (S07.completedTrunk (T.branch ω) t') ≤ η := by
  have hv : (T.path ω).1 ≠ ⊤ := h.2.2.1.1.2.1.ne
  have hc := P489.trunk_continuous h.2.2.2.2.1 hv
  set τ : ℝ≥0 := (T.path ω).1.toNNReal with hτ
  have hτ' : (τ : ℝ≥0∞) = (T.path ω).1 := ENNReal.coe_toNNReal hv
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := τ)).uniformContinuousOn_of_continuous hc.continuousOn) η hη
  have e (t : ℝ≥0) : S07.completedTrunk (T.branch ω) t = S07.completedTrunk (T.branch ω) (min t τ) := by
    rcases le_total t τ with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, S07.completedTrunk_after (T.branch ω) τ hτ'.ge,
        S07.completedTrunk_after (T.branch ω) t (hτ'.ge.trans (by exact_mod_cast h2))]
  refine ⟨δ / 2, half_pos hδ, fun t t' ht => ?_⟩
  rw [e t, e t']
  refine (h1 _ ⟨bot_le, min_le_right _ _⟩ _ ⟨bot_le, min_le_right _ _⟩ ?_).le
  rw [NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
  exact ((abs_min_sub_min_le_max _ _ _ _).trans (by simpa using ht)).trans_lt (half_lt_self hδ)

theorem image_near (j : ℕ) : Bornology.IsBounded (T.map ω j '' closedBall (0 : ℂ) 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (P492.continuousOn_ext _)).isBounded

theorem label_modulus (h : StepGeometry (T.step ω)) {j : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, |u - v| ≤ δ → dist (T.map ω j ((T.disk (T.shift j ω)).label u)) (T.map ω j ((T.disk (T.shift j ω)).label v)) ≤ η := by
  have hp : 0 < c.perimeter := piece_perimeter_pos h hc
  have hl := (h.2.2.2.2.2.2.2.2.2.1 j c hc).2.2.2.1
  obtain ⟨a, -, hJ⟩ := P489.exists_isJ h hc
  have hcont : ContinuousOn c.image (Icc 0 c.perimeter) := hJ.jordan.2.1
  have h1 : ContinuousOn (fun t => c.image (t * c.perimeter)) (Icc 0 1) :=
    hcont.comp (by fun_prop) fun t ht => ⟨mul_nonneg ht.1 hp.le, mul_le_of_le_one_left hp.le ht.2⟩
  have hper (y : LoopDisk) (t : ℝ) : y.label (t + 1) = y.label t := P482.label_per t
  by_cases hf : forward c = true
  · refine periodic_near (f := fun t => T.map ω j ((T.disk (T.shift j ω)).label t)) (fun t => by simp only [hper]) ?_ hη
    refine h1.congr fun t ht => ?_
    have := hl t ht
    rw [ite_eq_left hf] at this
    exact this
  · obtain ⟨δ, hδ, h2⟩ := periodic_near (f := fun t => T.map ω j ((T.disk (T.shift j ω)).label (-t))) (fun t => by
      rw [show -t = -(t + 1) + 1 by ring, hper]) (h1.congr fun t ht => by
        have := hl t ht
        rw [ite_eq_right hf] at this
        exact this) hη
    refine ⟨δ, hδ, fun u v huv => ?_⟩
    have := h2 (-u) (-v) (by rwa [show -u - -v = -(u - v) by ring, abs_neg])
    simpa only [neg_neg] using this

/-- **Moduli exist.** -/
theorem nodeMod_exists (h : StepGeometry (T.step ω)) (hk : ∀ j, RegularDisk (T.disk (T.shift j ω))) {η : ℝ} (hη : 0 < η) : ∃ s > 0, NodeMod T ω η s := by
  have hv : (T.path ω).1 ≠ ⊤ := h.2.2.1.1.2.1.ne
  have hfin := h.2.2.2.2.2.2.2.2.2.2.2.2.1 η hη
  have hj : ∀ j ∈ {n | (T.piece ω n).isSome ∧ η ≤ Metric.diam (T.map ω n '' closedBall 0 1)}, ∃ s > 0,
      (∀ t a, S07.jumpEnumeration (T.path ω) j = some (t, a) → s < S07.jumpSize (T.path ω) j ∧ s < (T.path ω).1.toReal - t) ∧
      ∀ u v : ℝ, |u - v| * S07.jumpSize (T.path ω) j ≤ s →
        dist (T.map ω j ((T.disk (T.shift j ω)).label u)) (T.map ω j ((T.disk (T.shift j ω)).label v)) ≤ η := by
    rintro j ⟨hj, -⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, he, hJ⟩ := P489.exists_isJ h hc
    obtain ⟨δ, hδ, h1⟩ := label_modulus h hc hη
    have hp : 0 < S07.jumpSize (T.path ω) j := by rw [P492.jumpSize_eq h hc]; exact piece_perimeter_pos h hc
    have ht : 0 < (T.path ω).1.toReal - c.time := by
      have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv).2 hJ.jump.2.1
      simpa using this
    refine ⟨min (S07.jumpSize (T.path ω) j / 2) (min (((T.path ω).1.toReal - c.time) / 2) (δ * S07.jumpSize (T.path ω) j)), by positivity, ?_, ?_⟩
    · intro t a' h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h2.symm.trans he))
      exact ⟨(min_le_left _ _).trans_lt (half_lt_self hp), ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht)⟩
    · intro u v huv
      exact h1 u v (le_of_mul_le_mul_right (huv.trans ((min_le_right _ _).trans (min_le_right _ _))) hp)
  choose! s hs h1 h2 using hj
  obtain ⟨δ, hδ, h3⟩ := trunk_near h hη
  obtain ⟨s₀, hs₀, h4⟩ : ∃ s₀ > 0, ∀ j ∈ {n | (T.piece ω n).isSome ∧ η ≤ Metric.diam (T.map ω n '' closedBall 0 1)}, s₀ ≤ s j := by
    rcases (hfin.toFinset).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun j hj => by have := hfin.mem_toFinset.2 hj; rw [he] at this; simp at this⟩
    · obtain ⟨j₀, hj₀, hmin⟩ := hfin.toFinset.exists_min_image s he
      exact ⟨s j₀, hs _ (hfin.mem_toFinset.1 hj₀), fun j hj => hmin j (hfin.mem_toFinset.2 hj)⟩
  have hsome {j : ℕ} (hj : (S07.jumpEnumeration (T.path ω) j).isSome) : (T.piece ω j).isSome := h.2.2.2.2.2.2.2.2.1 j hj
  have hsmall {j : ℕ} (hj : (S07.jumpEnumeration (T.path ω) j).isSome)
      (hn : j ∉ {n | (T.piece ω n).isSome ∧ η ≤ Metric.diam (T.map ω n '' closedBall 0 1)}) :
      ∀ u ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1, dist (T.map ω j u) (T.map ω j v) ≤ η := by
    intro u hu v hv
    have : Metric.diam (T.map ω j '' closedBall 0 1) < η := by
      by_contra h5; exact hn ⟨hsome hj, not_lt.1 h5⟩
    exact (Metric.dist_le_diam_of_mem (image_near j) (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)).trans this.le
  refine ⟨min s₀ δ, lt_min hs₀ hδ, fun j t a hj hor => ?_, fun t t' ht => h3 t t' (ht.trans (min_le_right _ _)), fun j hj u v huv => ?_⟩
  · refine hsmall (by rw [hj]; rfl) fun hm => ?_
    obtain ⟨g1, g2⟩ := h1 j hm t a hj
    have g3 := h4 j hm
    have g4 := min_le_left s₀ δ
    rcases hor with h5 | h5 <;> linarith
  · by_cases hm : j ∈ {n | (T.piece ω n).isSome ∧ η ≤ Metric.diam (T.map ω n '' closedBall 0 1)}
    · exact h2 j hm u v (huv.trans ((min_le_left _ _).trans (h4 j hm)))
    · have hlab (t : ℝ) : (T.disk (T.shift j ω)).label t ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, P482.label_norm (hk j)]
      exact hsmall hj hm _ (hlab u) _ (hlab v)

theorem nodeS_mod (h : StepGeometry (T.step ω)) (hk : ∀ j, RegularDisk (T.disk (T.shift j ω))) (m : ℕ) :
    NodeMod T ω (rad m) (nodeS T ω m) := by
  obtain ⟨s, hs, h1⟩ := nodeMod_exists h hk (rad_pos m)
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hs
  exact Nat.sInf_mem (s := {i : ℕ | NodeMod T ω (rad m) (1 / ((i : ℝ) + 1))}) ⟨i, h1.mono hi.le⟩

theorem carry_mod (j m : ℕ) : Carry T ω j m (carry T ω j m) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (P492.continuousOn_ext (T.shut ω j))) (4 * rad m) (by have := rad_pos m; positivity)
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
  exact Nat.sInf_mem (s := {m' | Carry T ω j m m'}) ⟨i, fun u hu v hv huv => (h1 u hu v hv (huv.trans hi)).le⟩

/-- **The moduli of all regular nodes are moduli.** -/
theorem modGood {Φ : FanSpace T Z} {z : Z} (h : ∀ a, StepGeometry (T.step (Φ.node z a))) : ModGood Φ z :=
  ⟨fun a hk m => nodeS_mod (h a) hk m, fun _ _ _ => carry_mod _ _⟩

#print axioms modGood
end CriticalFK.P1172
