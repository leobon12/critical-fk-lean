import CriticalFK.P1629Spread
import CriticalFK.P1734Final
import CriticalFK.P1302Borel

/-! P1796: a chart with a hole of macroscopic perimeter, at exactly n edges: the exchange of the filling of the hole bounds the
probability of a relation between the discrepancies by K times the one at random size. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1796
open I01 P1629 P594 S03 P1158 P1734

variable {c : FiniteChartCode} {bound : ℕ} {γ : IntVec c.key.schema.chunks} {κ : ℤ} {l : S12.Address} {M P : ℝ}

/-- A realized chart with the hole `l`, of perimeter comparable to `P`, and the relation. -/
def Holed (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks) (κ : ℤ) (l : S12.Address) (M P : ℝ) :
    Set (PalmSample × MosaicMarks) :=
  {w | w ∈ P1158.holeEvent c bound P l ∧ (M⁻¹ ≤ (diskPerimeter l w.1 : ℝ) / P ∧ (diskPerimeter l w.1 : ℝ) / P ≤ M) ∧
    (∑ i, γ i * (chartCoordinates c.key w.1 P w.2).e i) + κ = 0}

theorem holed_tied : Holed c bound γ κ l M P ⊆ Tied c bound γ κ P := fun _ h => ⟨h.1.1, h.2.2⟩

theorem sum_measurable (c : FiniteChartCode) (γ : IntVec c.key.schema.chunks) (κ : ℤ) (P : ℝ) :
    MeasurableSet {w : PalmSample × MosaicMarks | (∑ i, γ i * (chartCoordinates c.key w.1 P w.2).e i) + κ = 0} :=
  ((Finset.measurable_sum _ fun i _ => ((P1302.coordinates_measurable c P).2 i).const_mul (γ i)).add_const κ) (measurableSet_singleton 0)

theorem window_measurable (l : S12.Address) (M P : ℝ) :
    MeasurableSet {w : PalmSample × MosaicMarks | M⁻¹ ≤ (diskPerimeter l w.1 : ℝ) / P ∧ (diskPerimeter l w.1 : ℝ) / P ≤ M} :=
  ((P1157.diskPerimeter_measurable l).comp measurable_fst) (t := {n : ℕ | M⁻¹ ≤ (n : ℝ) / P ∧ (n : ℝ) / P ≤ M}) .of_discrete

theorem holed_measurable : MeasurableSet (Holed c bound γ κ l M P) :=
  (P1158.holeEvent_measurable c bound P l).inter ((window_measurable l M P).inter (sum_measurable c γ κ P))

theorem holed_good (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4) (h5 : CriticalFK.P1158.Gap5) (h6 : CriticalFK.P1158.Gap6)
    (h7 : CriticalFK.P1158.Gap7) (hc : HoleCoords) (hP : 1 < P) (hM : 0 < M) (m : MosaicMarks) :
    Good P l {x | (x, m) ∈ Holed c bound γ κ l M P} {F | 0 < F.1} := by
  have pos : ∀ x, (x, m) ∈ Holed c bound γ κ l M P → 0 < diskPerimeter l x := fun x hx => by
    have h1 := (inv_pos.2 hM).trans_le hx.2.1.1
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at h1
  refine ⟨measurable_prodMk_right holed_measurable, fun x hx => some_of_per (pos x hx), fun x hx D hD => ?_, fun a b _ _ h ha hb =>
    same_plain h3 ?_ a b h ha hb⟩
  · have := pos x hx
    rw [hD.perimeter] at this
    exact ⟨this, this⟩
  · intro x x' D D' ρ ho ht _ _ _ hd hx
    obtain ⟨hf, hm', -⟩ := P1158.step_event h4 h5 h6 h7 hP ho ht hd hx.1
    refine ⟨hf.hole, hm', ?_, ?_⟩
    · have e : diskPerimeter l x' = diskPerimeter l x := by rw [hf.hole.perimeter, hd.perimeter, ho.per]
      change M⁻¹ ≤ (diskPerimeter l x' : ℝ) / P ∧ (diskPerimeter l x' : ℝ) / P ≤ M
      rw [e]; exact hx.2.1
    · have e := hc c bound P l m x x' D D' ρ hP ho ht hd hf hx.1 hm'.1.2.1
      change (∑ i, γ i * (chartCoordinates c.key x' P m).e i) + κ = 0
      rw [e]; exact hx.2.2

/-- **The exchange**, for all marks with one constant. -/
theorem fixed_bound (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (h6 : CriticalFK.P1158.Gap6) (h7 : CriticalFK.P1158.Gap7) (hc : HoleCoords) (c : FiniteChartCode) (bound : ℕ)
    (γ : IntVec c.key.schema.chunks) (κ : ℤ) (l : S12.Address) (hM : 1 < M) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : MosaicMarks,
      exactPalmLaw n (unitScale n) {x | (x, m) ∈ Holed c bound γ κ l M (unitScale n)} ≤
        K * pairLaw (unitScale n) {x | (x, m) ∈ Holed c bound γ κ l M (unitScale n)} := by
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have hM0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have hM1 : M⁻¹ < M := (inv_lt_one_of_one_lt₀ hM).trans hM
  refine ⟨C * cst M⁻¹, ENNReal.mul_ne_top hC (cst_ne_top _), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (volume_bound hM0 hM1), h', hB.eventually_ge_atTop 2] with n g1 g3 hB2 m
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP2 : 2 ≤ unitScale n := le_max_left _ _
  have hP0 : 0 < unitScale n := by linarith
  set P := unitScale n with hPd
  have hz : pairLaw P (sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (sizeSet n) at g3
    rw [h0, mul_zero] at g3; exact absurd g3 (by simp)
  have p1 : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP0
  have ht := measure_ne_top (pairLaw P) (sizeSet n)
  have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_size n)]
  set S := {x | (x, m) ∈ Holed c bound γ κ l M P}
  have G : Good P l S {F | 0 < F.1} := holed_good h3 h4 h5 h6 h7 hc (by linarith) (by linarith) m
  have key : pairLaw P (S ∩ sizeSet n) ≤ cst M⁻¹ / (n + 1 : ℕ) * pairLaw P S :=
    size_bound h1 h2 (by linarith) G n _ fun x hx D hD v hv => by
      have hw : M⁻¹ ≤ (diskPerimeter l x : ℝ) / P ∧ (diskPerimeter l x : ℝ) / P ≤ M := hx.2.1
      rw [hD.perimeter, hP] at hw
      rw [crit_nonzero (G.hold x hx D hD).2, mul_one, ENNReal.le_div_iff_mul_le (.inl hn0) (.inl hnt), mul_comm]
      exact (mul_le_mul_right (measure_mono (t := {F | diskVolume F.2 = v}) fun F hF => hF.2) _).trans (g1 _ v hw.1 hw.2 hv)
  have e4 : (pairLaw P (sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (sizeSet n))⁻¹ = 1 * (pairLaw P (sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (sizeSet n) * (pairLaw P (sizeSet n))⁻¹ := mul_le_mul_left g3 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * (cst M⁻¹ / (n + 1 : ℕ) * pairLaw P S) := mul_le_mul' e4 key
    _ = C * cst M⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * pairLaw P S := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn0 hnt, mul_one]

/-- **One hole**: the relation is rare at exactly n edges too. -/
theorem holed_rare (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (h6 : CriticalFK.P1158.Gap6) (h7 : CriticalFK.P1158.Gap7) (hc : HoleCoords) (hs : SpreadFree)
    (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks) (hγ : γ ≠ 0) (κ : ℤ) (l : S12.Address) (hM : 1 < M) :
    Tendsto (fun n : ℕ => ((exactPalmLaw n (unitScale n)).prod mosaicMarkLaw) (Holed c bound γ κ l M (unitScale n))) atTop (𝓝 0) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  obtain ⟨K, hK, h⟩ := fixed_bound h1 h2 h3 h4 h5 h6 h7 hc c bound γ κ l hM
  have hP : Tendsto unitScale atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  have h8 := ENNReal.Tendsto.const_mul (a := K) ((hs c bound γ κ hγ).comp hP) (.inr hK)
  rw [mul_zero] at h8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8 (.of_forall fun _ => zero_le) ?_
  filter_upwards [h, P1161.size_probability.choose_spec.2] with n hn g3
  have hP0 : 0 < unitScale n := lt_of_lt_of_le two_pos (le_max_left _ _)
  have p1 : IsProbabilityMeasure (pairLaw (unitScale n)) := P659.pairLaw_probability P660.ring_law hP0
  have hz : pairLaw (unitScale n) (sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ _ * _ * pairLaw (unitScale n) (sizeSet n) at g3
    rw [h0, mul_zero] at g3; exact absurd g3 (by simp)
  have p2 : SFinite (exactPalmLaw n (unitScale n)) := by
    rw [exact_eq hz (measure_ne_top _ _)]; infer_instance
  change _ ≤ K * ((pairLaw (unitScale n)).prod mosaicMarkLaw) (Tied c bound γ κ (unitScale n))
  refine le_trans ?_ (mul_le_mul_right (measure_mono (holed_tied (l := l) (M := M))) K)
  rw [Measure.prod_apply_symm holed_measurable, Measure.prod_apply_symm holed_measurable, ← lintegral_const_mul' _ _ hK]
  exact lintegral_mono fun m => hn m

end CriticalFK.P1796
#print axioms CriticalFK.P1796.holed_rare
