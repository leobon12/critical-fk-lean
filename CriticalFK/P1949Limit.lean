import CriticalFK.P1949Close
import CriticalFK.P594Topology
import CriticalFK.P560Reach

/-! P1949: in the limit law of a block which is one terminal, on positive size, the source is uniform and independent of everything which is seen
from it (`fair_limit`), and the places of the labels are those of independent uniform points (`places_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1949
open I01 P1768

theorem reading_continuous : Continuous reading := by
  unfold reading costsOf payloadTree; fun_prop

abbrev Read := BlockParameter × View

/-- The average of a test under the reference law of the size P. -/
def refMean {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i]) (Ψ : DiskReading) (u : (ℕ → ℝ) × (ℕ → ℝ))
    (P : ℝ) (G : Read → ℝ) : ℝ :=
  ∫ a, ∫ s, G (blockParameter a P,diskFreshTree (a.2 (theDisk h)).2 s P (pairAreaUnit P),Ψ u (a.2 (theDisk h),s)) ∂seedsLaw ∂referenceBlockLaw c b P

section Limit
variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} (h : c.rows[b] = [.terminal i]) {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u))
  {ρ : Measure (BlockParameter × BlockPayload)} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)}
  (hw : S03.WeakLimit (fun j => referencePairLaw c b (P j) (readerOf Ψ (u j) c b)) ρ)
include hm hP hw

theorem limit_zero {G : Read → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ x, |G x| ≤ C)
    (hs : ∀ η > 0, ∃ N : ℝ, ∀ Q ≥ N, ∀ v, |refMean h Ψ v Q G| ≤ η) : ∫ x, G (reading x) ∂ρ = 0 := by
  let f : (BlockParameter × BlockPayload) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => G (reading x))
    (hG.comp reading_continuous) C fun x => hC _
  have h1 := hw.2.2 f
  refine tendsto_nhds_unique h1 ?_
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N,hN⟩ := hs (η / 2) (by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hP.eventually_ge_atTop N)
  refine ⟨n,fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h2 : ∫ x, f x ∂referencePairLaw c b (P j) (readerOf Ψ (u j) c b) = refMean h Ψ (u j) (P j) G :=
    law_integral h hm (u j) (P j) hG.measurable hC
  rw [h2]
  linarith [hN (P j) (hn j hj) (u j)]
end Limit

/-- The parameter of a block, from its size row. -/
def paramAt {c : FiniteChartCode} {b : Fin c.blocks} (P : ℝ)
    (q : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length × (Fin (c.dim b) → ℤ)) : BlockParameter :=
  blockParameter (b := b) (q,fun _ => ⟨0,S03.pointDisk⟩) P

/-- Size and duration of the first node. -/
def bigR (x : Read) : ℝ := min (x.1.1 0) (durN (x.2.1 []))

def fairTest (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) (ε : ℝ) (x : Read) : ℝ :=
  (F (srcN (x.2.1 []),labN (x.2.1 [])) - ∫ v, F (v,labN (x.2.1 [])) ∂seedLaw) * (g (x.1,bareT x.2.1,x.2.2) * cut ε (bigR x))

theorem ring_integral_continuous (F : (ℝ × Ring) →ᵇ ℝ) : Continuous fun L : Ring => ∫ v, F (v,L) ∂seedLaw :=
  continuous_of_dominated (bound := fun _ => ‖F‖) (fun L => (F.continuous.comp (by fun_prop : Continuous fun v : ℝ => (v,L))).measurable.aestronglyMeasurable)
    (fun L => ae_of_all _ fun v => F.norm_coe_le_norm _) (integrable_const _) (ae_of_all _ fun v => F.continuous.comp (by fun_prop))

theorem ring_integral_le (F : (ℝ × Ring) →ᵇ ℝ) (L : Ring) : |∫ v, F (v,L) ∂seedLaw| ≤ ‖F‖ := by
  have := norm_integral_le_of_norm_le_const (μ := seedLaw) (ae_of_all _ fun v => F.norm_coe_le_norm (v,L))
  simpa using this

theorem fairTest_continuous (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) (ε : ℝ) : Continuous (fairTest F g ε) := by
  have h1 : Continuous fun x : Read => x.2.1 [] := by fun_prop
  have h2 : Continuous fun x : Read => (x.1,bareT x.2.1,x.2.2) :=
    continuous_fst.prodMk ((bareT_continuous.comp (by fun_prop)).prodMk (by fun_prop))
  have h3 : Continuous bigR := (by fun_prop : Continuous fun x : Read => x.1.1 0).min (durN_continuous.comp h1)
  exact ((F.continuous.comp ((srcN_continuous.comp h1).prodMk (labN_continuous.comp h1))).sub
    ((ring_integral_continuous F).comp (labN_continuous.comp h1))).mul ((g.continuous.comp h2).mul ((cut_continuous ε).comp h3))

theorem prod_le {A B x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem weight_le (g : Read →ᵇ ℝ) (ε : ℝ) (x : Read) (t : ℝ) : |g x * cut ε t| ≤ ‖g‖ := by
  have h1 : |cut ε t| ≤ 1 := by rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le _ _
  simpa using prod_le (g.norm_coe_le_norm x) h1

theorem fairTest_le (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) (ε : ℝ) (x : Read) : |fairTest F g ε x| ≤ 2 * ‖F‖ * ‖g‖ := by
  refine prod_le ?_ (weight_le g ε _ _)
  refine (abs_sub _ _).trans ?_
  have := F.norm_coe_le_norm (srcN (x.2.1 []),labN (x.2.1 []))
  rw [Real.norm_eq_abs] at this
  linarith [ring_integral_le F (labN (x.2.1 []))]

/-- The test with the source slot k of p slots in place of the source, less its average over k. -/
def slotTest (F : (ℝ × Ring) →ᵇ ℝ) (g : Read →ᵇ ℝ) (ε : ℝ) (s : BlockParameter) (p k : ℕ) (v : View) : ℝ :=
  if p = 0 then 0 else (F ((k:ℝ) / p,labN (v.1 [])) - (1 / p : ℝ) * ∑ l ∈ Finset.range p, F ((l:ℝ) / p,labN (v.1 []))) *
    (g (s,bareT v.1,v.2) * cut ε (min (s.1 0) (durN (v.1 []))))

theorem slotTest_sum (F g ε s p v) : ∑ k ∈ Finset.range p, slotTest F g ε s p k v = 0 := by
  unfold slotTest
  split_ifs with hp
  · simp
  · rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    rw [← mul_assoc (p:ℝ), mul_one_div_cancel this, one_mul, sub_self, zero_mul]

theorem slotTest_le (F g ε s p k v) : |slotTest F g ε s p k v| ≤ 2 * ‖F‖ * ‖g‖ := by
  unfold slotTest
  split_ifs with hp
  · simp; positivity
  · refine prod_le ?_ (weight_le g ε _ _)
    refine (abs_sub _ _).trans ?_
    have h1 := F.norm_coe_le_norm ((k:ℝ) / p,labN (v.1 []))
    rw [Real.norm_eq_abs] at h1
    have h2 : |(1 / p : ℝ) * ∑ l ∈ Finset.range p, F ((l:ℝ) / p,labN (v.1 []))| ≤ ‖F‖ := by
      have hp' : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      rw [abs_mul, abs_of_pos (by positivity)]
      have h3 := (Finset.abs_sum_le_sum_abs (fun l : ℕ => F ((l:ℝ) / p,labN (v.1 []))) (Finset.range p)).trans
        (Finset.sum_le_card_nsmul _ _ ‖F‖ fun l _ => F.norm_coe_le_norm _)
      rw [Finset.card_range, nsmul_eq_mul] at h3
      calc _ ≤ (1 / p : ℝ) * (p * ‖F‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by field_simp
    linarith

theorem slotTest_measurable (F g ε s p k) : Measurable (slotTest F g ε s p k) := by
  unfold slotTest
  split_ifs with hp
  · exact measurable_const
  · have h1 : Continuous fun v : View => labN (v.1 []) := labN_continuous.comp (by fun_prop)
    have h2 : Continuous fun v : View => (s,bareT v.1,v.2) :=
      continuous_const.prodMk ((bareT_continuous.comp (by fun_prop)).prodMk (by fun_prop))
    refine Continuous.measurable ?_
    exact ((F.continuous.comp (continuous_const.prodMk h1)).sub (continuous_const.mul (continuous_finsetSum _ fun l _ =>
      F.continuous.comp (continuous_const.prodMk h1)))).mul ((g.continuous.comp h2).mul
      ((cut_continuous ε).comp (continuous_const.min (durN_continuous.comp (by fun_prop)))))

theorem slotTest_zero {F g} {ε : ℝ} (hε : 0 < ε) (s p k) (v : View) (h : ¬ 0 < durN (v.1 [])) : slotTest F g ε s p k v = 0 := by
  unfold slotTest
  split_ifs
  · rfl
  · rw [cut_zero hε ((min_le_right _ _).trans ((not_lt.1 h).trans hε.le)), mul_zero, mul_zero]

end CriticalFK.P1949
