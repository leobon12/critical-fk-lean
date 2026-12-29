import CriticalFK.P1985Dom
import CriticalFK.P1956Mass

/-! P1985: events of small mass under the simple measure have small mass under the reference; the two cases which are used: an event which is
thin for ONE word when all else is fixed, and an event which reads the first integers only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1985
open I01 P1298 P1431 P1956

variable (c : FiniteChartCode)

/-- Keys with the event. -/
def keys (E : F07.IntVec c.firsts → (ℕ → List S08.RawMove) → Prop) : Set (RawChartKey c) := {k | E k.2.2.1 (keyWord c k)}

theorem key_small (hc : c.Separable) {τ : ℝ} (hτ : 0 < τ) : ∃ δ ζ P₀ : ℝ, 0 < δ ∧ 0 < ζ ∧ ∀ P ≥ P₀, 1 < P → ∀ E,
    ∑' Y, S13.gaussianWeight P 1 0 Y * bundle c δ P E Y ≤
      ENNReal.ofReal ζ * (ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts * ENNReal.ofReal (F05.peelingTime P / P ^ 2) ^ c.key.schema.sweeps) →
    completedReferenceLaw c P (keys c E) ≤ ENNReal.ofReal τ := by
  let N : ℝ := Fintype.card (FreeSweep c)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let θ := τ / (8 * (N + 1))
  have hθ : 0 < θ := by positivity
  have hdens := fun c hc => P1430.Gap5_of P1427.Gap2_of c hc
  obtain ⟨B, P₁, hrows⟩ := P1406.rows_tight c hc θ hθ
  obtain ⟨κ₀, P₂, hκ₀, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc) B
  let θ' := min θ (θ * κ₀)
  have hθ' : 0 < θ' := lt_min hθ (by positivity)
  choose δf Pf hδf hshort using fun i : FreeSweep c => P1431.Gap6_of hdens c hc i.1 i.2 θ' hθ'
  have hsN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ θ / (sweepTotal c * (2 * Real.exp 1) + 1) ∧ ∀ i, δ ≤ δf i) ∧ 0 < δ := by
    have a1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ θ / (sweepTotal c * (2 * Real.exp 1) + 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < θ / (sweepTotal c * (2 * Real.exp 1) + 1) by positivity)] with x hx using hx.2.le
    have a2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ δf i :=
      eventually_all.2 fun i => by filter_upwards [Ioo_mem_nhdsGT (hδf i)] with x hx using hx.2.le
    exact ((a1.and a2).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hmean⟩ := mean_bundle c hc δ
  let ζ := θ * κ₀ / C
  have hζ : 0 < ζ := by positivity
  obtain ⟨P₃, hdisc⟩ := eventually_atTop.1 ((tendsto_order.1 (discrepancy_vanishes c κ₀ hκ₀)).2 _ (ENNReal.ofReal_pos.2 hθ))
  obtain ⟨P₄, hPf⟩ := eventually_atTop.1 (eventually_all.2 fun i : FreeSweep c => eventually_ge_atTop (Pf i))
  refine ⟨δ, ζ, max (max P₁ P₂) (max P₃ P₄), hδ, hζ, fun p hp hj4 E hE => ?_⟩
  have q1 := (le_max_left _ _).trans ((le_max_left _ _).trans hp)
  have q2 := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have hj1 := hdisc p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))
  have hj3 := hPf p ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  set μ := Measure.pi fun b => referenceBlockLaw c b p
  have hmeas : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  let G₁ : Set (BlockAtoms c) := {a | ∃ b i, B < |rowsOf c p a b i|}
  let G₂ : Set (BlockAtoms c) := {a | κ₀ ≤ discrepancySize c p a}
  have hG : μ (G₁ ∪ G₂) ≤ ENNReal.ofReal (2 * θ) := by
    refine (measure_union_le _ _).trans ((add_le_add (hrows p q1 hj4) hj1.le).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hθ.le hθ.le, two_mul]
  have hlow' : ∀ a ∈ supported c, a ∉ G₁ ∪ G₂ → ENNReal.ofReal κ₀ ≤ completionScale c p * ∑' n, nuisanceMass c p a n := by
    intro a ha hn
    rw [mem_union, not_or] at hn
    refine hlow p q2 hj4 a ha (fun b i => ?_) (not_le.1 hn.2).le
    by_contra h
    exact hn.1 ⟨b, i, not_le.1 h⟩
  have b1 : completedReferenceLaw c p {k | k.1 ∈ (longBlocks c δ p)ᶜ} ≤ ENNReal.ofReal θ := by
    rw [block_marginal]
    refine (short_blocks c p hj4 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by positivity)] at hδ1
    nlinarith [Real.exp_pos 1]
  have b2 : ∀ i : FreeSweep c, completedReferenceLaw c p {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p} ≤ ENNReal.ofReal (4 * θ) := by
    intro i
    have hT := peelingTime_pos hj4
    refine (measure_mono fun k hk => ?_).trans ((short_reference c hc p hj4 i.1 (δf i) κ₀ θ hκ₀ hθ (G₁ ∪ G₂) hlow').trans ?_)
    · exact lt_of_lt_of_le hk (mul_le_mul_of_nonneg_right (hδ2 i) hT.le)
    · have h1 : μ {a | ENNReal.ofReal (θ * κ₀) ≤ shortTotal c p a i.1 (δf i)} ≤ ENNReal.ofReal θ :=
        (measure_mono fun a ha => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ha).trans
          ((hshort i p (hj3 i) hj4).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      refine (add_le_add (add_le_add hG h1) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) hθ.le, ← ENNReal.ofReal_add (by positivity) hθ.le]
      congr 1; ring
  have b3 : completedReferenceLaw c p (longKeys c δ p E) ≤ ENNReal.ofReal (3 * θ) := by
    let U : Set (BlockAtoms c) := (G₁ ∪ G₂) ∪ (supported c)ᶜ
    have hU : μ U ≤ ENNReal.ofReal (2 * θ) := by
      refine (measure_union_le _ _).trans ((add_le_add hG (blocks_supported c hc p hj4).le).trans (le_of_eq (add_zero _)))
    rw [completedReferenceLaw, Measure.compProd_apply (Set.to_countable _).measurableSet]
    have hpt : ∀ a, S13.kernelOrZero (nuisanceLaw c p) a (Prod.mk a ⁻¹' longKeys c δ p E) ≤
        ENNReal.ofReal κ₀⁻¹ * (completionScale c p * ∑' n, if (a, n) ∈ longKeys c δ p E then nuisanceMass c p a n else 0) + U.indicator (fun _ => 1) a := by
      intro a
      rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
      by_cases ha : a ∈ U
      · rw [indicator_of_mem ha]
        have := P562.nuisanceLaw_probability c p a
        exact prob_le_one.trans le_add_self
      · have ha' := ha
        simp only [U, mem_union, mem_compl_iff, not_or, not_not] at ha'
        exact le_trans (law_set c p κ₀ hj4 hκ₀ a _ (hlow' a ha'.2 (by rw [mem_union, not_or]; exact ha'.1))) le_self_add
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
    have h1 : ENNReal.ofReal κ₀⁻¹ * ENNReal.ofReal (C * ζ) ≤ ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_mul (inv_pos.2 hκ₀).le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [ζ]; field_simp))
    refine (add_le_add ((mul_le_mul_right (hmean p hj4 E ζ hζ.le hE) _).trans h1) hU).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hθ.le (by positivity)]; congr 1; ring
  have b4 : completedReferenceLaw c p (⋃ i : FreeSweep c, {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p}) ≤ ENNReal.ofReal (N * (4 * θ)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => b2 i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0]
  have hsub : keys c E ⊆ longKeys c δ p E ∪ ({k | k.1 ∈ (longBlocks c δ p)ᶜ} ∪
      ⋃ i : FreeSweep c, {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p}) := by
    intro k hk
    by_cases h1 : k.1 ∈ longBlocks c δ p
    swap; · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ i : FreeSweep c, ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p
    · obtain ⟨i, hi⟩ := h2
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
    push Not at h2
    exact Or.inl ⟨h1, h2, hk⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add b3 ((measure_union_le _ _).trans (add_le_add b1 b4))).trans ?_))
  rw [← ENNReal.ofReal_add hθ.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : θ * (8 * (N + 1)) = τ := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- All long words with one end point. -/
theorem lay_total {δ C P : ℝ} (H : ∀ P : ℝ, 1 < P → ∀ z, layer P δ (fun _ => True) z ≤ ENNReal.ofReal (C * (F05.peelingTime P / P ^ 2))) (hP : 1 < P) (z) :
    ∑' v, lay δ (F05.peelingTime P) z v ≤ ENNReal.ofReal (C * (F05.peelingTime P / P ^ 2)) := by
  refine le_trans (le_of_eq ?_) (H P hP z)
  rw [← lay_sum]; simp

/-- **An event which is thin for one word, given all else.** -/
theorem word_small (hc : c.Separable) {τ : ℝ} (hτ : 0 < τ) : ∃ δ ζ P₀ : ℝ, 0 < δ ∧ 0 < ζ ∧ ∀ P ≥ P₀, 1 < P → ∀ E,
    ∀ i₀ < c.key.schema.sweeps, (∀ Y u z, layer P δ (fun v => E Y (Function.update u i₀ v)) z ≤ ENNReal.ofReal (ζ * (F05.peelingTime P / P ^ 2))) →
      completedReferenceLaw c P (keys c E) ≤ ENNReal.ofReal τ := by
  obtain ⟨δ, ζ, P₀, hδ, hζ, h⟩ := key_small c hc hτ
  obtain ⟨C, hC, H⟩ := layer_all hδ
  set S := c.key.schema.sweeps
  refine ⟨δ, C * (ζ / C ^ S), P₀, hδ, by positivity, fun P hP hP1 E i₀ hi₀ hE => h P hP hP1 E ?_⟩
  have hT := peelingTime_pos hP1
  have hP0 : 0 < P := by linarith
  set t := F05.peelingTime P / P ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have h1 : ∀ Y, bundle c δ P E Y ≤ ENNReal.ofReal ζ * ENNReal.ofReal t ^ S := by
    intro Y
    have h2 := P1955.prod_slab (fun (i : Fin S) v => lay δ (F05.peelingTime P) (ends c Y i.val) v) (fun u => E Y (ext c u)) ⟨i₀, hi₀⟩
      (ENNReal.ofReal (C * t)) (ENNReal.ofReal (ζ / C ^ S)) (fun i => lay_total H hP1 _) (fun x => ?_)
    · refine h2.trans (le_of_eq ?_)
      rw [Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hζ.le]
      congr 1; rw [mul_pow]; field_simp
    · have e3 : ∀ v, ext c (fun a => if a = ⟨i₀, hi₀⟩ then v else x a) = Function.update (ext c x) i₀ v := fun v => by
        rw [← ext_update c x ⟨i₀, hi₀⟩ v]
        congr 1; funext a
        by_cases ha : a = ⟨i₀, hi₀⟩
        · subst ha; rw [Function.update_self]; exact ite_eq_left rfl
        · rw [Function.update_of_ne ha]; exact ite_eq_right ha
      refine (le_of_eq (tsum_congr fun v => ?_)).trans ((lay_sum P δ (fun v => E Y (Function.update (ext c x) i₀ v)) (ends c Y i₀)).le.trans
        ((hE Y _ _).trans (le_of_eq ?_)))
      · rw [← e3 v]
        refine congrArg (fun u => if E Y (ext c u) then lay δ (F05.peelingTime P) (ends c Y i₀) v else 0) ?_
        funext a
        by_cases ha : a = ⟨i₀, hi₀⟩
        · subst ha; exact (dite_eq_left rfl).trans (ite_eq_left rfl).symm
        · exact (dite_eq_right ha).trans (ite_eq_right ha).symm
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (h1 Y) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (gauss_all _ P hP1.le) _).trans (le_of_eq (by ring))

/-- **An event which reads the first integers only.** -/
theorem first_small (hc : c.Separable) {τ : ℝ} (hτ : 0 < τ) : ∃ ζ P₀ : ℝ, 0 < ζ ∧ ∀ P ≥ P₀, 1 < P → ∀ F : F07.IntVec c.firsts → Prop,
    ∑' Y, (if F Y then S13.gaussianWeight P 1 0 Y else 0) ≤ ENNReal.ofReal ζ * ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts →
      completedReferenceLaw c P {k | F k.2.2.1} ≤ ENNReal.ofReal τ := by
  obtain ⟨δ, ζ, P₀, hδ, hζ, h⟩ := key_small c hc hτ
  obtain ⟨C, hC, H⟩ := layer_all hδ
  set S := c.key.schema.sweeps
  refine ⟨ζ / C ^ S, P₀, by positivity, fun P hP hP1 F hF => h P hP hP1 (fun Y _ => F Y) ?_⟩
  have hT := peelingTime_pos hP1
  have hP0 : 0 < P := by linarith
  set t := F05.peelingTime P / P ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have h1 : ∀ Y, S13.gaussianWeight P 1 0 Y * bundle c δ P (fun Y _ => F Y) Y ≤ (if F Y then S13.gaussianWeight P 1 0 Y else 0) * ENNReal.ofReal (C * t) ^ S := by
    intro Y
    unfold bundle
    split_ifs with hY
    · refine mul_le_mul_right ?_ _
      rw [P309.tsum_fin_prod S fun i v => lay δ (F05.peelingTime P) (ends c Y i.val) v]
      refine (Finset.prod_le_prod fun i _ => lay_total H hP1 _).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left hF _).trans (le_of_eq ?_)
  have e : ENNReal.ofReal (ζ / C ^ S) * ENNReal.ofReal (C * t) ^ S = ENNReal.ofReal ζ * ENNReal.ofReal t ^ S := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hζ.le]
    congr 1; rw [mul_pow]; field_simp
  rw [mul_right_comm, e]; ring

/-- Forms of the first coordinates. -/
theorem form_small (hc : c.Separable) {w : Fin c.firsts → ℝ} (hw : w ≠ 0) (q : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P →
    completedReferenceLaw c P {k | |form c w P k.2.2.1 - q| < η} ≤ ENNReal.ofReal τ := by
  obtain ⟨ζ, P₁, hζ, h⟩ := first_small c hc hτ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw
  obtain ⟨η, hη, P₂, hl⟩ := P1955.line_sum hi₀ hζ
  refine ⟨η, max P₁ P₂, hη, fun P hP hP1 => h P ((le_max_left _ _).trans hP) hP1 (fun Y => |form c w P Y - q| < η) ?_⟩
  have hP0 : 0 < P := by linarith
  have e : ∀ Y : Fin c.firsts → ℤ, S13.gaussianWeight P 1 0 Y = ∏ k, P1406.gw P (Y k) := by
    intro Y
    rw [P309.gaussianWeight_prod]
    exact Finset.prod_congr rfl fun k _ => by simp [P1406.gw]
  simp only [e]
  have h2 := P1955.prod_slab (fun (_ : Fin c.firsts) y => P1406.gw P y) (fun Y => |form c w P Y - q| < η) i₀
    (ENNReal.ofReal (4 * Real.exp 1 * P)) (ENNReal.ofReal ζ) (fun _ => gauss_sum P hP1.le) (fun Y => ?_)
  · rw [Fintype.card_fin] at h2; exact h2
  · let x : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i * (Y i : ℝ) - q * P
    refine (ENNReal.tsum_le_tsum fun y => ?_).trans (hl P ((le_max_right _ _).trans hP) hP1 x)
    have e2 : ∀ Y' : Fin c.firsts → ℤ, Y' i₀ = y → (∀ i ≠ i₀, Y' i = Y i) → form c w P Y' - q = (w i₀ * y + x) / P := by
      intro Y' a1 a2
      unfold form
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), a1]
      have : ∀ i ∈ Finset.univ.erase i₀, w i * ((Y' i : ℝ) / P) = w i * (Y i : ℝ) / P := fun i hi => by
        rw [a2 i (Finset.ne_of_mem_erase hi)]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_div]
      simp only [x]; field_simp; ring
    split_ifs with h3 h4 h4
    · exact le_rfl
    · refine absurd ?_ h4
      rw [e2, abs_div, abs_of_pos hP0, div_lt_iff₀ hP0] at h3
      · exact h3.le
      · exact dite_eq_left rfl
      · exact fun i hi => dite_eq_right hi
    · exact zero_le
    · exact le_rfl

end CriticalFK.P1985
