import CriticalFK.P1172Moduli
import CriticalFK.P151Readout
import CriticalFK.P754Meas
import CriticalFK.P472Links
import CriticalFK.P908Rim
import CriticalFK.P660Weld

/-! P1418: at almost every sample `NodeMod` is a countable condition: jumps, a countable dense set of the closed disc, the trunk at the times
of jumps, rational labels. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1418
open S48 S07 P1172

/-- Two values of a continuous function are compared from inside, on a set which is dense between them. -/
theorem pair_near {f : ℝ → ℂ} (hf : Continuous f) {S : Set ℝ} {x y η : ℝ} (hxy : x < y)
    (hS : ∀ a b, x ≤ a → a < b → b ≤ y → ∃ d ∈ S, d ∈ Ioo a b)
    (H : ∀ d ∈ S, ∀ d' ∈ S, |d - d'| ≤ |x - y| → dist (f d) (f d') ≤ η) : dist (f x) (f y) ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hf x (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', h2⟩ := Metric.continuous_iff.1 hf y (ε / 2) (half_pos hε)
  obtain ⟨d, hd, d1, d2⟩ := hS x (min (x + δ) ((x + y) / 2)) le_rfl (lt_min (by linarith) (by linarith)) ((min_le_right _ _).trans (by linarith))
  obtain ⟨d', hd', d3, d4⟩ := hS (max (y - δ') ((x + y) / 2)) y ((by linarith : x ≤ (x + y) / 2).trans (le_max_right _ _))
    (max_lt (by linarith) (by linarith)) le_rfl
  have e1 := d2.trans_le (min_le_left _ _)
  have e2 := d2.trans_le (min_le_right _ _)
  have e3 := (le_max_left _ _).trans_lt d3
  have e4 := (le_max_right _ _).trans_lt d3
  have g1 := h1 d (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have g2 := h2 d' (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have g3 := H d hd d' hd' (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
  have := dist_triangle4 (f x) (f d) (f d') (f y)
  rw [dist_comm] at g1
  linarith

/-- The countable dense set of the closed disc. -/
def pt (n : ℕ) : ClosedDisk := TopologicalSpace.denseSeq ClosedDisk n

theorem pt_dense : Dense (range fun p : ℕ × ℕ => (pt p.1, pt p.2)) :=
  (TopologicalSpace.denseRange_denseSeq ClosedDisk).prodMap (TopologicalSpace.denseRange_denseSeq ClosedDisk)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem map_eq (j : ℕ) (u : ClosedDisk) : T.map ω j u = T.shut ω j u := dite_eq_left u.2

/-- The place of the label `u` of the jump disk `j`. -/
def spot (T : TreeSpace Ω) (j : ℕ) (u : ℝ) (ω : Ω) : ℂ := T.map ω j ((T.disk (T.shift j ω)).label u)

/-- The countable form of `NodeMod`. -/
def Read (T : TreeSpace Ω) (η s : ℝ) (ω : Ω) : Prop :=
  (∀ j, (jumpEnumeration (T.path ω) j).isSome → jumpSize (T.path ω) j ≤ s ∨ (T.path ω).1.toReal - (P660.jumpAt (T.path ω) j).1 ≤ s →
    ∀ p q, dist (T.shut ω j (pt p)) (T.shut ω j (pt q)) ≤ η) ∧
  (∀ i j, (jumpEnumeration (T.path ω) i).isSome → (jumpEnumeration (T.path ω) j).isSome →
    |((P660.jumpAt (T.path ω) i).1 : ℝ) - (P660.jumpAt (T.path ω) j).1| ≤ s → dist (spot T i 0 ω) (spot T j 0 ω) ≤ η) ∧
  ∀ j, (jumpEnumeration (T.path ω) j).isSome → ∀ u v : ℚ, |(u : ℝ) - v| * jumpSize (T.path ω) j ≤ s → dist (spot T j u ω) (spot T j v ω) ≤ η

/-- The trunk at the time of a jump. -/
theorem trunk_spot (h : StepGeometry (T.step ω)) {j : ℕ} (hj : (jumpEnumeration (T.path ω) j).isSome) :
    completedTrunk (T.branch ω) (P660.jumpAt (T.path ω) j).1 = spot T j 0 ω := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.2.2.2.2.2.2.2.2.1 j hj)
  obtain ⟨a, he, hJ⟩ := P489.exists_isJ h hc
  have e : P660.jumpAt (T.path ω) j = (c.time, a) := by simp [P660.jumpAt, he]
  have h1 := (h.2.2.2.2.2.2.2.2.2.1 j c hc).2.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul, neg_zero, ite_self] at h1
  rw [e, completedTrunk_before _ _ hJ.jump.2.1]
  exact (P489.trunk_jump h.2.2.1 hJ).1.trans h1.symm

theorem spot_continuous (h : StepGeometry (T.step ω)) {j : ℕ} (hj : (jumpEnumeration (T.path ω) j).isSome) :
    Continuous fun u => spot T j u ω := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h.2.2.2.2.2.2.2.2.1 j hj)
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h1⟩ := label_modulus h hc (half_pos hε)
  exact ⟨δ, hδ, fun y hy => (h1 y x (by rw [← Real.dist_eq]; exact hy.le)).trans_lt (half_lt_self hε)⟩

theorem read_iff (h : StepGeometry (T.step ω)) (hI : IntrinsicClock (T.path ω)) {η s : ℝ} (hη : 0 ≤ η) :
    NodeMod T ω η s ↔ Read T η s ω := by
  have hv : (T.path ω).1 ≠ ⊤ := h.2.2.1.1.2.1.ne
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj hs p q => ?_, fun i j hi hj hs => ?_, fun j hj u v hs => h3 j hj u v hs⟩
    · obtain ⟨⟨t, a⟩, he⟩ := Option.isSome_iff_exists.1 hj
      have e : P660.jumpAt (T.path ω) j = (t, a) := by simp [P660.jumpAt, he]
      rw [e] at hs
      have := h1 j t a he hs (pt p) (pt p).2 (pt q) (pt q).2
      rwa [map_eq, map_eq] at this
    · rw [← trunk_spot h hi, ← trunk_spot h hj]; exact h2 _ _ hs
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j t a he hs u hu v hv => ?_, ?_, fun j hj u v hs => ?_⟩
    · have hj : (jumpEnumeration (T.path ω) j).isSome := by rw [he]; rfl
      have e : P660.jumpAt (T.path ω) j = (t, a) := by simp [P660.jumpAt, he]
      have g := h1 j hj (by rw [e]; exact hs)
      have hc : IsClosed {p : ClosedDisk × ClosedDisk | dist (T.shut ω j p.1) (T.shut ω j p.2) ≤ η} :=
        isClosed_le (by fun_prop) continuous_const
      have := hc.closure_subset_iff.2 (by rintro _ ⟨p, rfl⟩; exact g p.1 p.2) (pt_dense (⟨u, hu⟩, ⟨v, hv⟩))
      rw [show T.map ω j u = T.shut ω j ⟨u, hu⟩ from dite_eq_left hu, show T.map ω j v = T.shut ω j ⟨v, hv⟩ from dite_eq_left hv]
      exact this
    · set τ : ℝ≥0 := (T.path ω).1.toNNReal with hτ
      have hτ' : (τ : ℝ≥0∞) = (T.path ω).1 := ENNReal.coe_toNNReal hv
      have hc : Continuous fun x : ℝ => completedTrunk (T.branch ω) x.toNNReal :=
        (P489.trunk_continuous h.2.2.2.2.1 hv).comp continuous_real_toNNReal
      have key : ∀ t t' : ℝ≥0, t < t' → t' ≤ τ → |(t : ℝ) - t'| ≤ s →
          dist (completedTrunk (T.branch ω) t) (completedTrunk (T.branch ω) t') ≤ η := by
        intro t t' htt ht' hs
        have := pair_near hc (S := {x | ∃ j, (jumpEnumeration (T.path ω) j).isSome ∧ x = (P660.jumpAt (T.path ω) j).1}) (x := t) (y := t') (η := η)
          (by exact_mod_cast htt) (fun a b ha hab hb => ?_) ?_
        · simpa using this
        · have ha0 : 0 ≤ a := t.2.trans ha
          lift a to ℝ≥0 using ha0
          obtain ⟨c, c1, c2⟩ := exists_between hab
          lift c to ℝ≥0 using a.2.trans c1.le
          obtain ⟨u, hu, hJ⟩ := P472.jumps_dense hI .left (s := a) (t := c) (by exact_mod_cast c1) (by
            rw [← hτ']
            exact_mod_cast (c2.trans_le hb).trans_le (NNReal.coe_le_coe.2 ht'))
          obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 (T.path ω)).1 (u, .left)).1 hJ
          exact ⟨u, ⟨n, by rw [hn]; rfl, by simp [P660.jumpAt, hn]⟩, by exact_mod_cast hu.1, (by exact_mod_cast hu.2 : (u : ℝ) < c).trans c2⟩
        · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd
          simp only [Real.toNNReal_coe]
          rw [trunk_spot h hi, trunk_spot h hj]
          exact h2 i j hi hj (hd.trans hs)
      have e (t : ℝ≥0) : completedTrunk (T.branch ω) t = completedTrunk (T.branch ω) (min t τ) := by
        rcases le_total t τ with h2 | h2
        · rw [min_eq_left h2]
        · rw [min_eq_right h2, completedTrunk_after (T.branch ω) τ hτ'.ge,
            completedTrunk_after (T.branch ω) t (hτ'.ge.trans (by exact_mod_cast h2))]
      intro t t' hs
      rw [e t, e t']
      have hd : |((min t τ : ℝ≥0) : ℝ) - (min t' τ : ℝ≥0)| ≤ s := by
        rw [NNReal.coe_min, NNReal.coe_min]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hs (by rw [sub_self, abs_zero]; exact (abs_nonneg _).trans hs))
      rcases lt_trichotomy (min t τ) (min t' τ) with h4 | h4 | h4
      · exact key _ _ h4 (min_le_right _ _) hd
      · rw [h4, dist_self]; exact hη
      · rw [dist_comm]; exact key _ _ h4 (min_le_right _ _) (by rwa [abs_sub_comm])
    · have key : ∀ u v : ℝ, u < v → |u - v| * jumpSize (T.path ω) j ≤ s → dist (spot T j u ω) (spot T j v ω) ≤ η := by
        intro u v huv hs
        refine pair_near (spot_continuous h hj) (S := range ((↑) : ℚ → ℝ)) huv (fun a b _ hab _ => ?_) ?_
        · obtain ⟨q, hq⟩ := exists_rat_btwn hab; exact ⟨q, ⟨q, rfl⟩, hq⟩
        · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hd
          exact h3 j hj p q ((mul_le_mul_of_nonneg_right hd (P660.jump_pos hj).le).trans hs)
      rcases lt_trichotomy u v with h4 | h4 | h4
      · exact key u v h4 hs
      · rw [h4, dist_self]; exact hη
      · rw [dist_comm]; exact key v u h4 (by rwa [abs_sub_comm])

end CriticalFK.P1418
