import CriticalFK.P370Basic
import CriticalFK.P370Raw
import CriticalFK.P370Extract
import CriticalFK.P546Near

/-! P370. Lemma 9.3, growth: first failures cannot occur, hence the winding quantiles grow. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P370
open S17

/-- The threshold of the run which starts at `m`. -/
def unit (σ : ℝ) (m j : ℕ) : ℝ := (2 : ℝ) ^ (σ * ((j : ℝ) - m))

theorem unit_pos (σ : ℝ) (m j : ℕ) : 0 < unit σ m j := Real.rpow_pos_of_pos (by norm_num) _

/-- The lower test at the scale `j` of the run which starts at `m`. -/
def Pass (ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞)) (σ q : ℝ) (m j : ℕ) : Prop :=
  ν j {z | z.2 < ENNReal.ofReal (unit σ m j)} ≤ ENNReal.ofReal q

theorem unit_back (ξ σ T : ℝ) (m j i : ℕ) (hij : i ≤ j) (hT : T = unit σ m j) :
    (2 : ℝ) ^ ((ξ - σ) * (i : ℝ)) * (T * S18.weight ξ (i : ℤ)) = unit σ m (j - i) := by
  rw [hT, unit, unit, S18.weight, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    Nat.cast_sub hij]
  congr 1
  push_cast
  ring

theorem normalized_lt {x : ℝ≥0∞} {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    x / ENNReal.ofReal d < ENNReal.ofReal t ↔ x < ENNReal.ofReal (t * d) := by
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hd).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul ht]

theorem normalized_le {x : ℝ≥0∞} {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    x / ENNReal.ofReal d ≤ ENNReal.ofReal t ↔ x ≤ ENNReal.ofReal (t * d) := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hd).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul ht]

/-- Along long successful runs, at a deterministic extraction of their last indices, all budgets
in the units of the run escape. The test at the last index itself is not assumed. -/
theorem run_escape {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {O : Window}
    {W : ℕ → Type} {ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞)} {g : S15.ShellGeometry} {s : S15.Shell}
    {ξ q a b σ : ℝ} (hξ : 0 < ξ) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hσξ : σ < ξ) (hC : ScaleCompactness (Ω := Ω) O W ν g s ξ (1 / 10) q a b)
    (m j : ℕ → ℕ) (hj : StrictMono j) (hlong : Tendsto (fun n => j n - m n) atTop atTop)
    (hrun : ∀ n i, m n ≤ i → i < j n → Pass ν σ q (m n) i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun n => ν (j (r n)) {z | z.2 ≤ ENNReal.ofReal (t * unit σ (m (r n)) (j (r n)))})
        atTop (𝓝 0) ∧
      Tendsto (fun n => ν (j (r n)) {z | z.1 ≤ ENNReal.ofReal (t * unit σ (m (r n)) (j (r n)))})
        atTop (𝓝 0) := by
  obtain ⟨r, μ, E, D, hr, hden, hX, hlaw⟩ :=
    hC j (fun n => unit σ (m n) (j n)) hj (fun n => unit_pos _ _ _)
  have hX' := hX
  obtain ⟨hμ, hD, hband, hread, hae, ⟨-, -, hunits, -⟩, -⟩ := hX'
  have hmeas : ∀ i n, Measurable
      (fun ω => (windingCost (E i) ω n g s, traversalCost (E i) ω n g s)) :=
    fun i n => measurable_costs (hread i).2.1 g s n
  have hall := infinite_lower hξ hq hq1 ha hb (sub_pos.2 hσξ) hX (by
    intro i hi
    filter_upwards [hlaw i, (hlong.comp hr.tendsto_atTop).eventually_ge_atTop i] with n hn hin
    have hin' : i ≤ j (r n) - m (r n) := hin
    have hidx : ((j (r n) : ℤ) - (i : ℤ)).toNat = j (r n) - i := by omega
    have hp := hrun (r n) (j (r n) - i) (by omega) (by omega)
    rw [Pass, ← hidx, ← hn, Measure.map_apply (hmeas i n)
      (measurableSet_lt measurable_snd measurable_const), hidx] at hp
    refine le_trans (le_of_eq ?_) hp
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, normalizedTraversal]
    rw [normalized_lt ((hread i).1 n) (Real.rpow_nonneg (by norm_num) _), hunits i n, hden n,
      unit_back ξ σ _ (m (r n)) (j (r n)) i (by omega) rfl])
  obtain ⟨M, a', -, -, -, -, hfinal⟩ := P372.U9_retest_of Ω O W μ hμ (P546.bandData (E 0) g s) D g s (hread 0).1
    (P546.bandData_reader (hread 0).2.1 hband) (P546.within_splicing (hread 0).2.2) hD hband
    (by filter_upwards [hae] with ω hω
        exact ⟨hω.1, P546.bandData_mesh (hread 0).2.2.1 hband (hω.2 0).1⟩) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨h2, h1⟩ := hfinal (fun c => (hall c).mono fun _ => P546.lowerAt_near) t
  have e : (P546.bandData (E 0) g s).denominator = (E 0).denominator := rfl
  simp only [normalizedTraversal, P546.bandData_traversal, e] at h2
  simp only [normalizedWinding, P546.bandData_winding hband, e] at h1
  have hidx0 : ∀ n, ((j (r n) : ℤ) - 0).toNat = j (r n) := fun n => by simp
  refine ⟨r, hr, ?_, ?_⟩
  · refine Tendsto.congr' ?_ (tendsto_of_le_liminf_of_limsup_le zero_le h2.le)
    filter_upwards [hlaw 0] with n hn
    rw [hidx0 n] at hn
    rw [← hn, Measure.map_apply (hmeas 0 n) (measurableSet_le measurable_snd measurable_const)]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage]
    rw [normalized_le ((hread 0).1 n) ht, hden n]
  · refine Tendsto.congr' ?_ (tendsto_of_le_liminf_of_limsup_le zero_le h1.le)
    filter_upwards [hlaw 0] with n hn
    rw [hidx0 n] at hn
    rw [← hn, Measure.map_apply (hmeas 0 n) (measurableSet_le measurable_fst measurable_const)]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage]
    rw [normalized_le ((hread 0).1 n) ht, hden n]

theorem L9_3_growth_repaired_of : S17.L9_3_growth_repaired := by
  intro Ω _ _ O W ν g s ξ q a b ε hξ hq hq8 ha hb hε hε4 hν h0 hfin hC σ hσ hσξ
  have hq1 : q < 1 := by linarith
  -- no first failure
  obtain ⟨S, hS⟩ := F11.no_first_failure (Pass ν σ q) (by
    intro L
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1
      (raw_escape hC ((2 : ℝ) ^ (σ * (L : ℝ))))) _ (ENNReal.ofReal_pos.2 hq))
    refine ⟨J, fun m hm l hl => (measure_mono fun z hz => ?_).trans (hJ (m + l) (by omega))⟩
    have hz' : z.2 < ENNReal.ofReal (unit σ m (m + l)) := hz
    refine hz'.le.trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hσ.le)
    have : (l : ℝ) ≤ L := by exact_mod_cast hl
    push_cast
    linarith) (by
    intro m f hm hmf hlong hpre
    by_contra hcon
    push Not at hcon
    have hf : Tendsto f atTop atTop := tendsto_atTop_mono hmf hm.tendsto_atTop
    obtain ⟨φ, hφ, hfφ⟩ := strictMono_subseq_of_tendsto_atTop hf
    obtain ⟨r, hr, h2, -⟩ := run_escape hξ hq hq1 ha hb hσξ hC (m ∘ φ) (f ∘ φ) hfφ
      (hlong.comp hφ.tendsto_atTop) (fun n i h h' => hpre (φ n) i h h') zero_le_one
    obtain ⟨n, hn⟩ := (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hq)).exists
    refine hcon (φ (r n)) (le_trans (measure_mono fun z hz => ?_) hn.le)
    have hz' : z.2 < ENNReal.ofReal (unit σ (m (φ (r n))) (f (φ (r n)))) := hz
    simpa [one_mul] using hz'.le)
  -- the quantiles
  have hquant := (E9_1_of (fun j => (ν j).map Prod.fst)
    (fun j => by have := hν j; exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩)
    (fun j => by
      show (ν j).map Prod.fst {0} = 0
      rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
      exact h0 j)
    (by
      refine hfin.congr fun j => ?_
      rw [Measure.map_apply measurable_fst measurableSet_Iio]
      rfl) ε hε hε4).2
  refine ⟨(2 : ℝ) ^ (-(σ * S)), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  by_contra hcon
  have hfr : ∃ᶠ j in atTop, S18.A (fun j => (ν j).map Prod.fst) ε j < unit σ S j := by
    rw [frequently_atTop]
    intro J
    push Not at hcon
    obtain ⟨j, hj, hlt⟩ := hcon J
    refine ⟨j, hj, hlt.trans_eq ?_⟩
    rw [unit, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop
    ((hfr.and_eventually hquant).and_eventually (eventually_ge_atTop S))
  obtain ⟨r, hr, -, h1⟩ := run_escape hξ hq hq1 ha hb hσξ hC (fun _ => S) j hj
    ((tendsto_sub_atTop_nat S).comp hj.tendsto_atTop) (fun n i h _ => hS S le_rfl i h)
    zero_le_two
  have hp : 0 < ENNReal.ofReal (1 - 2 * ε) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const hp).exists
  obtain ⟨⟨hA, hB, -⟩, -⟩ := hbad (r n)
  refine absurd (hB.trans ?_) (not_le.2 hn)
  rw [Measure.map_apply measurable_fst measurableSet_Iic]
  refine measure_mono fun z hz => ?_
  have hz' : z.1 ≤ _ := hz
  exact hz'.trans (ENNReal.ofReal_le_ofReal (by linarith))

end CriticalFK.P370
