import CriticalFK.P1830Defs

/-! P1830. Given the bare map the marked link is uniform on its loop: `sampler` is the sum over the loops i of the chance of i times
the mean over the links of i (`sampler_loops`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1830
open I01 P704

theorem coins_probability : IsProbabilityMeasure coins := by
  have : IsProbabilityMeasure S08.fairSide := ⟨by simpa [S08.fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)⟩
  unfold coins; infer_instance

/-- The history without the marked link, if the loop i is central. -/
def loopHistory (P : ℝ) (b : Bare) (i : Loops b) (σ : ℕ → Bool) (p : Pool) : History :=
  let M := ST1.representative b.2.1
  let y : FiniteSample b.1 := (b.2,fun _ => 0)
  let area := areaOf (ST4.pushedArea M.1 b.2.2)
  (((area,area.toFiniteMeasure.restrict (blueAt b i)),
    ((simpleLoop (finiteTrace y i)).elim (ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _))) (·.val),
      (signedAt b σ true,signedAt b σ false))),
    (pairAreaUnit P * (2 * (b.1 + 1) : ℝ),p))

theorem freeHistory_loop (P : ℝ) (b : Bare) (t : ST1.Flag (ST4.size b.1)) (σ : ℕ → Bool) (p : Pool) :
    freeHistory P b t σ p = loopHistory P b (loopThrough b t) σ p := rfl

theorem weight_top (P : ℝ) (b : Bare) (t : ST1.Flag (ST4.size b.1)) : weightAt P b t ≠ ⊤ := by
  unfold weightAt palmWeight; split_ifs <;> simp

/-- Only counted flags have weight. -/
theorem weight_side {P : ℝ} {b : Bare} {t : ST1.Flag (ST4.size b.1)} (h : t.2 ≠ false) : weightAt P b t = 0 := by
  unfold weightAt palmWeight
  exact ite_eq_right fun a => h a.1

/-- The weight is the same for all counted flags of one loop. -/
theorem weight_loop (P : ℝ) (b : Bare) {t u : ST1.Flag (ST4.size b.1)} (h : loopThrough b t = loopThrough b u) (ht : t.2 = u.2) :
    weightAt P b t = weightAt P b u :=
  P1832.palmWeight_start (k := b.1) (b.2,fun _ => 0) P h ht

theorem chance_links (P : ℝ) (b : Bare) (i : Loops b) :
    chanceAt P b i = (massAt P b).toReal⁻¹ * ∑ t ∈ linksOf b i, (weightAt P b t).toReal := by
  have h : ∑ t with loopThrough b t = i, weightAt P b t = ∑ t ∈ linksOf b i, weightAt P b t := by
    symm
    refine Finset.sum_subset (fun t ht => ?_) fun t ht hn => weight_side fun hf => hn ?_
    · simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
    · simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2, hf⟩
  rw [chanceAt, h, ENNReal.toReal_div, ENNReal.toReal_sum fun t _ => weight_top P b t, inv_mul_eq_div]

/-- On one loop a weighted sum is the whole weight times the mean over the links. -/
theorem links_uniform (P : ℝ) (b : Bare) (i : Loops b) (g : ST1.Flag (ST4.size b.1) → ℝ) :
    ∑ t ∈ linksOf b i, (weightAt P b t).toReal * g t =
      (∑ t ∈ linksOf b i, (weightAt P b t).toReal) * (((linksOf b i).card : ℝ)⁻¹ * ∑ t ∈ linksOf b i, g t) := by
  rcases (linksOf b i).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [h]
  have hc : ((linksOf b i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hu)
  have hw : ∀ t ∈ linksOf b i, (weightAt P b t).toReal = (weightAt P b u).toReal := fun t ht => by
    simp only [linksOf, Finset.mem_filter] at ht hu
    rw [weight_loop P b (ht.2.1.trans hu.2.1.symm) (ht.2.2.trans hu.2.2.symm)]
  rw [Finset.sum_congr rfl fun t ht => by rw [hw t ht], Finset.sum_congr rfl hw, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **The marked link is uniform on its loop.** -/
theorem sampler_loops (P : ℝ) {G : P1831.History → ℝ} (b : Bare)
    (hG : ∀ (i : Loops b) (w : ST1.Sphere), Integrable (fun p => G (loopHistory P b i p.1 p.2,w)) (coins.prod poolLaw)) :
    sampler P G b = ∑ i : Loops b, chanceAt P b i *
      ∫ p, linkMean b i (fun w => G (loopHistory P b i p.1 p.2,w)) ∂coins.prod poolLaw := by
  let g (t : ST1.Flag (ST4.size b.1)) : ℝ := ∫ p, G (loopHistory P b (loopThrough b t) p.1 p.2,startAt b t) ∂coins.prod poolLaw
  have h1 : sampler P G b = (massAt P b).toReal⁻¹ * ∑ t, (weightAt P b t).toReal * g t := rfl
  have h2 : ∑ t, (weightAt P b t).toReal * g t = ∑ i : Loops b, ∑ t ∈ linksOf b i, (weightAt P b t).toReal * g t := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    refine Finset.sum_subset (fun t ht => ?_) fun t ht hn => ?_
    · simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
    · rw [weight_side fun hf => hn ?_]
      · simp
      · simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2, hf⟩
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [links_uniform, chance_links, ← mul_assoc]
  congr 1
  simp only [linkMean]
  rw [integral_const_mul, integral_finsetSum _ fun t _ => hG i _]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [linksOf, Finset.mem_filter] at ht
  simp only [g, ht.2.1]

end CriticalFK.P1830
