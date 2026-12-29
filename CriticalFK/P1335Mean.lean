import CriticalFK.P1335Swap

/-! P1335: redrawing the part behind a loop. A small set behind has a small mean number of loops compared with a fixed set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- Number of loops with the front in `N` and the pair (perimeter, volume) behind in `F`. -/
def loops (N : Set Reading) (F : Reading → Finset ℕ) (V : Set ℤ) (x : PalmSample) : ℝ≥0∞ :=
  ((Finset.univ.filter fun L => L ≠ center x ∧ nearRead x L ∈ N ∧ far x L ∈ F (nearRead x L) ∧ (vol x L : ℤ) ∈ V).card : ℝ≥0∞)

theorem loops_measurable (N F V) : Measurable (loops N F V) := plain_measurable _ fun _ _ _ _ _ => rfl

theorem reading_countable : Countable Reading := by unfold Reading; infer_instance

theorem loops_sum (N F V) (x : PalmSample) : loops N F V x =
    ∑' q : Reading × ℕ × ℕ, if q.1 ∈ N ∧ q.2.1 ∈ F q.1 ∧ (q.2.2 : ℤ) ∈ V then readCount q.1 q.2.1 q.2.2 x else 0 := by
  have e1 : ∀ q : Reading × ℕ × ℕ, (if q.1 ∈ N ∧ q.2.1 ∈ F q.1 ∧ (q.2.2 : ℤ) ∈ V then readCount q.1 q.2.1 q.2.2 x else 0) =
      ∑ L : Loop x, if (L ≠ center x ∧ nearRead x L ∈ N ∧ far x L ∈ F (nearRead x L) ∧ (vol x L : ℤ) ∈ V) ∧
        q = (nearRead x L, far x L, vol x L) then (1 : ℝ≥0∞) else 0 := by
    rintro ⟨ρ, l, v⟩
    split_ifs with h
    · unfold readCount
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun L _ => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨h1, rfl, rfl, rfl⟩; exact ⟨⟨h1, h⟩, rfl⟩
      · rintro ⟨⟨h1, -⟩, h2⟩
        cases h2
        exact ⟨h1, rfl, rfl, rfl⟩
    · refine (Finset.sum_eq_zero fun L _ => ite_eq_right ?_).symm
      rintro ⟨⟨-, h1⟩, h2⟩
      cases h2
      exact h h1
  simp_rw [e1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  unfold loops
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [tsum_eq_single (nearRead x L, far x L, vol x L)]
  · simp only [and_true]
  · intro q hq; exact ite_eq_right fun h => hq h.2

/-- The volume takes values in the natural numbers. -/
theorem mass_sum (k l : ℕ) (V : Set ℤ) : farMass k l V = ∑' v : ℕ, if (v : ℤ) ∈ V then farMass k l {(v : ℤ)} else 0 := by
  have hm : Measurable fun D : S03.Disk l => S03.diskVolume D := .of_discrete
  have hc : Measurable fun n : ℕ => (n : ℤ) := .of_discrete
  have e0 : ∀ V : Set ℤ, S03.volumeLaw l V = ((S03.criticalDisk l).map S03.diskVolume) ((fun n : ℕ => (n : ℤ)) ⁻¹' V) := by
    intro V
    rw [← Measure.map_apply hc (.of_discrete), Measure.map_map hc hm]; rfl
  have e1 : ∀ v : ℕ, (fun n : ℕ => (n : ℤ)) ⁻¹' {(v : ℤ)} = {v} := fun v => by ext n; simp
  unfold farMass
  rw [e0, ← Measure.tsum_indicator_apply_singleton _ _ (.of_discrete), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [e0, e1]
  by_cases h : (v : ℤ) ∈ V
  · rw [ite_eq_left h, indicator_of_mem (show v ∈ (fun n : ℕ => (n : ℤ)) ⁻¹' V from h)]
  · rw [ite_eq_right h, indicator_of_notMem (show v ∉ (fun n : ℕ => (n : ℤ)) ⁻¹' V from h), mul_zero]

theorem loops_mean {P : ℝ} {A : Reading → ℝ≥0∞} (hA : ∀ (ρ : Reading) (l v : ℕ),
    ∫⁻ x, readCount ρ l v x ∂pairLaw P = A ρ * farMass ρ.1.2 l {(v : ℤ)}) (N F V) :
    ∫⁻ x, loops N F V x ∂pairLaw P = ∑' ρ : Reading, if ρ ∈ N then A ρ * ∑ l ∈ F ρ, farMass ρ.1.2 l V else 0 := by
  have := reading_countable
  simp_rw [loops_sum]
  have hm : ∀ q : Reading × ℕ × ℕ, Measurable fun x => if q.1 ∈ N ∧ q.2.1 ∈ F q.1 ∧ (q.2.2 : ℤ) ∈ V then readCount q.1 q.2.1 q.2.2 x else 0 := by
    intro q
    split_ifs
    · exact readCount_measurable _ _ _
    · exact measurable_const
  rw [lintegral_tsum fun q => (hm q).aemeasurable, ENNReal.tsum_prod']
  refine tsum_congr fun ρ => ?_
  have e1 : ∀ q : ℕ × ℕ, ∫⁻ x, (if ρ ∈ N ∧ q.1 ∈ F ρ ∧ (q.2 : ℤ) ∈ V then readCount ρ q.1 q.2 x else 0) ∂pairLaw P =
      if ρ ∈ N ∧ q.1 ∈ F ρ ∧ (q.2 : ℤ) ∈ V then A ρ * farMass ρ.1.2 q.1 {(q.2 : ℤ)} else 0 := by
    intro q
    split_ifs
    · exact hA ρ q.1 q.2
    · exact lintegral_zero
  simp only [e1]
  by_cases hN : ρ ∈ N
  · simp only [hN, true_and, ite_true]
    rw [ENNReal.tsum_prod', tsum_eq_sum (s := F ρ) fun l hl => by simp [hl], Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [hl, true_and]
    rw [mass_sum ρ.1.2 l V, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    split_ifs <;> simp
  · simp [hN]

/-- **Redrawing.** -/
theorem loops_le {P : ℝ} {A : Reading → ℝ≥0∞} (hA : ∀ (ρ : Reading) (l v : ℕ),
    ∫⁻ x, readCount ρ l v x ∂pairLaw P = A ρ * farMass ρ.1.2 l {(v : ℤ)}) {N : Set Reading} {F G : Reading → Finset ℕ} {V W : Set ℤ} {ε : ℝ≥0∞}
    (h : ∀ ρ ∈ N, ∑ l ∈ F ρ, farMass ρ.1.2 l V ≤ ε * ∑ l ∈ G ρ, farMass ρ.1.2 l W) :
    ∫⁻ x, loops N F V x ∂pairLaw P ≤ ε * ∫⁻ x, loops N G W x ∂pairLaw P := by
  rw [loops_mean hA, loops_mean hA, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ρ => ?_
  split_ifs with hρ
  · calc A ρ * ∑ l ∈ F ρ, farMass ρ.1.2 l V ≤ A ρ * (ε * ∑ l ∈ G ρ, farMass ρ.1.2 l W) := by gcongr; exact h ρ hρ
      _ = _ := by ring
  · simp

theorem loops_prob {P : ℝ} (N F V) {S : Set PalmSample} (h : ∀ x ∈ S, 1 ≤ loops N F V x) :
    pairLaw P S ≤ ∫⁻ x, loops N F V x ∂pairLaw P := by
  calc pairLaw P S ≤ pairLaw P {x | 1 ≤ loops N F V x} := measure_mono h
    _ = 1 * pairLaw P {x | 1 ≤ loops N F V x} := (one_mul _).symm
    _ ≤ _ := mul_meas_ge_le_lintegral (loops_measurable N F V) 1

theorem one_le_loops {N F V} {x : PalmSample} {L : Loop x} (h : L ≠ center x ∧ nearRead x L ∈ N ∧ far x L ∈ F (nearRead x L) ∧ (vol x L : ℤ) ∈ V) :
    1 ≤ loops N F V x := by
  unfold loops
  exact_mod_cast Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

end CriticalFK.P1335
