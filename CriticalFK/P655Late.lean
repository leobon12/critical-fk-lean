import CriticalFK.P484Path
import CriticalFK.S48DefsFan

/-! P655: `S48.PathNearLate` is an event. As in P484Path; the number of the last step before the final time is kept. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S07 S48 P484

variable (ε : ℝ) (dt : ℝ≥0) (p : ℕ → ℝ × ℝ) (N : ℕ)

/-- The clause of `PathNearLate` for a step path; the final time is not before the end of the step `N`. -/
def StepLate (v : CornerPath) : Prop :=
  ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧ dist (p ⌊l t / dt⌋₊) (v.2.val t) < ε) ∧ N ≤ ⌊l h / dt⌋₊

variable {ε dt p N}

theorem stepLate_of_finite (hε : 0 < ε) (hd : 0 < dt) {M : ℕ} (hN : N ≤ M) {c : ℕ → ℕ} {n : ℕ} {v : CornerPath}
    (H : FiniteNear ε dt p M c n v) : ∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧ dist (p ⌊l t / dt⌋₊) (v.2.val t) < ε) ∧ (N : ℝ≥0) * dt < l h := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, y, h9, h10, h11⟩ := H
  set h := TopologicalSpace.denseSeq ℝ≥0 n
  have hs : StrictMono fun i : ℕ => (i : ℝ≥0) * dt := fun i j hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd
  obtain ⟨l, a1, a2⟩ := exists_clock (s := fun i : ℕ => (i : ℝ≥0) * dt) (τ := tau c v) hε (by simp) (by simp [tau]) hs M h4 h6
  obtain ⟨l', b1, b2, b3⟩ := extend (l := l) h5 (w := y) (by rw [a1 M le_rfl]; exact h9) (a2 _ le_rfl) h11
  refine ⟨h, h1, h2, h3, l', fun t ht => ?_, by
    rw [b2]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) zero_le) h9⟩
  rcases le_or_gt (tau c v M) t with hM | hM
  · refine ⟨b3 t hM ht, ?_⟩
    have e : ⌊l' t / dt⌋₊ = M := by
      refine floor_of hd ?_ (lt_of_le_of_lt ?_ h10)
      · rw [← a1 M le_rfl, ← b1 _ le_rfl]; exact l'.monotone hM
      · rw [← b2]; exact l'.monotone ht
    rw [e]; exact h8 t hM ht
  · rw [b1 t hM.le]
    refine ⟨a2 t hM.le, ?_⟩
    have hex : ∃ i, t < tau c v i := ⟨M, hM⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have := Nat.find_spec hex
      rw [h0] at this
      exact not_lt_zero (this.trans_eq (by simp [tau]))
    have k1 : t < tau c v (k + 1) := hk ▸ Nat.find_spec hex
    have k2 : tau c v k ≤ t := not_lt.1 (Nat.find_min hex (by omega))
    have k3 : k + 1 ≤ M := hk ▸ Nat.find_min' hex hM
    have e : ⌊l t / dt⌋₊ = k := by
      refine floor_of hd ?_ ?_
      · rw [← a1 k (by omega)]; exact l.monotone k2
      · rw [← a1 (k + 1) k3]; exact l.strictMono k1
    rw [e]; exact h7 k (by omega) t k2 k1

theorem finite_of_stepLate (hd : 0 < dt) {v : CornerPath}
    (H : StepLate ε dt p N v) : ∃ (M : ℕ) (_ : N ≤ M) (c : ℕ →₀ ℕ) (n : ℕ), FiniteNear ε dt p M c n v := by
  obtain ⟨h, h1, h2, h3, l, hl, hN⟩ := H
  set M := ⌊l h / dt⌋₊ with hM
  obtain ⟨m1, m2⟩ := mem_floor hd (l h)
  rw [← hM] at m1 m2
  have hrc : Tendsto v.2.val (𝓝[>] h) (𝓝 (v.2.val h)) := v.2.property.isRightContinuous h
  have q1 : ∀ᶠ u : ℝ≥0 in 𝓝[>] h, (u : ℝ≥0∞) < v.1 :=
    nhdsWithin_le_nhds ((ENNReal.continuous_coe.tendsto h).eventually (gt_mem_nhds h1))
  have q2 : ∀ᶠ u in 𝓝[>] h, perimeter v u < ε :=
    ((continuous_fst.add continuous_snd).tendsto _ |>.comp hrc).eventually (gt_mem_nhds h3)
  have q3 : ∀ᶠ u in 𝓝[>] h, |(l u : ℝ) - u| < ε := by
    have hc : Continuous fun u : ℝ≥0 => |(l u : ℝ) - u| :=
      ((NNReal.continuous_coe.comp l.continuous).sub NNReal.continuous_coe).abs
    exact nhdsWithin_le_nhds ((hc.tendsto h).eventually (gt_mem_nhds (hl h le_rfl).1))
  have q4 : ∀ᶠ u in 𝓝[>] h, l u < ((M + 1 : ℕ) : ℝ≥0) * dt :=
    nhdsWithin_le_nhds ((l.continuous.tendsto h).eventually (gt_mem_nhds m2))
  have q5 : ∀ᶠ u in 𝓝[>] h, dist (p M) (v.2.val u) < ε :=
    ((continuous_const.dist continuous_id).tendsto _ |>.comp hrc).eventually (gt_mem_nhds (hl h le_rfl).2)
  obtain ⟨r, hr, hq⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one h)).1
    (q1.and (q2.and (q3.and (q4.and q5))))
  obtain ⟨n, n1, n2⟩ := exists_dense hr
  set h' := TopologicalSpace.denseSeq ℝ≥0 n
  obtain ⟨r1, r2, r3, r4, -⟩ := hq ⟨n1, n2⟩
  let σ : ℕ → ℝ≥0 := fun i => l.symm ((i : ℝ≥0) * dt)
  have hσ (i : ℕ) : l (σ i) = (i : ℝ≥0) * dt := l.apply_symm_apply _
  have hσm : StrictMono σ := fun i j hij => l.symm.strictMono (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hd)
  have hσh : ∀ i ≤ M, σ i ≤ h := fun i hi => by
    rw [← l.le_iff_le, hσ]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) zero_le).trans m1
  have hfl : ∀ i t, σ i ≤ t → t < σ (i + 1) → ⌊l t / dt⌋₊ = i := fun i t a b => by
    refine floor_of hd ?_ ?_
    · rw [← hσ]; exact l.monotone a
    · rw [← hσ]; exact l.strictMono b
  have key : ∀ i, ∃ k, i + 1 ≤ M → σ i < cand k v ∧ cand k v ≤ σ (i + 1) ∧
      ((((i + 1 : ℕ) : ℝ≥0) * dt : ℝ≥0) : ℝ) - ε < cand k v ∧
      ∀ u, cand k v ≤ u → u ≤ σ (i + 1) → dist (p (i + 1)) (v.2.val u) < ε := fun i => by
    by_cases hi : i + 1 ≤ M
    · have a1 := hl _ (hσh _ hi)
      rw [hfl _ _ le_rfl (hσm (Nat.lt_succ_self _)), hσ] at a1
      have a2 : max (σ i) (Real.toNNReal ((((i + 1 : ℕ) : ℝ≥0) * dt : ℝ≥0) - ε)) < σ (i + 1) := by
        refine max_lt (hσm (Nat.lt_succ_self _)) ?_
        have a3 : 0 < σ (i + 1) := zero_le.trans_lt (hσm (Nat.succ_pos i))
        have := (abs_lt.1 a1.1).2
        rw [← Real.toNNReal_coe (r := σ (i + 1))]
        exact (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast a3)).2 (by linarith)
      obtain ⟨k, k1, k2, k3⟩ := cand_shift v a2 (lt_of_le_of_lt (by exact_mod_cast hσh _ hi) h1)
        (A := {z | dist (p (i + 1)) z < ε}) (isOpen_lt (by fun_prop) continuous_const) a1.2
      refine ⟨k, fun _ => ⟨(le_max_left _ _).trans_lt k1, k2, ?_, k3⟩⟩
      have := (le_max_right _ _).trans_lt k1
      exact lt_of_le_of_lt (Real.le_coe_toNNReal _) (by exact_mod_cast this)
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using key
  let c' : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (M + 1)) (fun i => if i ≤ M then c (i - 1) else 0)
    fun i hi => by
      by_contra h0
      exact hi (ite_eq_right fun h => h0 (Finset.mem_range.2 (by omega)))
  have t0 : tau c' v 0 = 0 := by simp [tau]
  have ts : ∀ i, i + 1 ≤ M → tau c' v (i + 1) = cand (c i) v := fun i hi => by
    unfold tau
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    congr 1
    change (if i + 1 ≤ M then c (i + 1 - 1) else 0) = c i
    rw [ite_eq_left hi]; rfl
  have s0 : σ 0 = 0 := by
    have : l (σ 0) = l 0 := by
      rw [hσ, show l 0 = 0 from l.map_bot]; simp
    exact l.injective this
  have tle : ∀ i ≤ M, tau c' v i ≤ σ i := fun i hi => by
    rcases i with _ | i
    · rw [t0]; exact zero_le
    · rw [ts i hi]; exact (hc i hi).2.1
  have tgt : ∀ i, i + 1 ≤ M → σ i < tau c' v (i + 1) := fun i hi => by rw [ts i hi]; exact (hc i hi).1
  have tnear : ∀ i ≤ M, ∀ u, tau c' v i ≤ u → u ≤ σ i → dist (p i) (v.2.val u) < ε := fun i hi u a b => by
    rcases i with _ | i
    · have hu : u = 0 := le_antisymm (b.trans_eq s0) zero_le
      subst hu
      have := (hl 0 zero_le).2
      rwa [hfl 0 0 (s0.le) (s0 ▸ hσm Nat.zero_lt_one)] at this
    · rw [ts i hi] at a; exact (hc i hi).2.2.2 u a b
  refine ⟨M, hN, c', n, ⟨r1, ?_, r2⟩, fun i hi => (tle i hi.le).trans_lt (tgt i hi), ?_, fun i hi => ?_, fun i hi t a b => ?_,
    fun t a b => ?_, l h', m1.trans_lt (l.strictMono n1), r4, r3⟩
  · have : (h : ℝ) < h' := by exact_mod_cast n1
    linarith
  · exact ((tle M le_rfl).trans (hσh M le_rfl)).trans_lt n1
  · rcases i with _ | i
    · have := (hl 0 zero_le).1
      rw [t0]; simpa using (abs_nonneg _).trans_lt this
    · rw [ts i hi]
      obtain ⟨-, k2, k3, -⟩ := hc i hi
      have a1 := (abs_lt.1 (hl _ (hσh _ hi)).1).1
      rw [hσ] at a1
      have k2' : ((cand (c i) v : ℝ≥0) : ℝ) ≤ σ (i + 1) := by exact_mod_cast k2
      rw [abs_lt]; constructor <;> linarith
  · rcases le_or_gt t (σ i) with h0 | h0
    · exact tnear i hi.le t a h0
    · have b' := b.trans_le (tle (i + 1) hi)
      have := (hl t (b'.le.trans (hσh _ hi))).2
      rwa [hfl i t h0.le b'] at this
  · rcases le_or_gt t (σ M) with h0 | h0
    · exact tnear M le_rfl t a h0
    · rcases le_or_gt t h with h5 | h5
      · have := (hl t h5).2
        rwa [floor_of hd (by rw [← hσ]; exact l.monotone h0.le) ((l.monotone h5).trans_lt m2)] at this
      · exact (hq ⟨h5, b.trans_lt n2⟩).2.2.2.2

end CriticalFK.P655
#print axioms CriticalFK.P655.finite_of_stepLate
#print axioms CriticalFK.P655.stepLate_of_finite
