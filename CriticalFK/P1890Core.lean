import CriticalFK.P1840

/-! P1890, one sequence of bare maps (no probability). `sums_tendsto`: a sum over the loops of the map, weighted by their chances, converges to the
sum over the loops of the label. `links_of_sums`: if such sums of (mean over links) × (bump at a loop) converge for a countable family of bumps, then the mean
over the links converges along every sequence of loops which converges to a loop of positive chance. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1890
open ST3 P1830 I01 P704 P1840

section Sequence
variable {P : ℕ → ℝ} {b : ℕ → Bare} {v : Label} {q : Label × Loop → ℝ}

/-- The chance-weighted sum over the loops of one bare map. -/
def spread (P : ℝ) (b : Bare) (u : Loops b → ℝ) : ℝ := ∑ i : Loops b, chanceAt P b i * u i

/-- The same for the label. -/
def total (q : Label × Loop → ℝ) (v : Label) (J : Loop → ℝ) : ℝ := ∑' o : Occurrence v.1.1.2, q (v,occurrenceLoop o) * J (occurrenceLoop o)

theorem sums_tendsto (hl : Tendsto (fun j => loopsAt (b j)) atTop (𝓝 v.1.1.2)) (h0 : ∀ j, massAt (P j) (b j) ≠ 0) (hq : ∀ p, 0 ≤ q p)
    (hq1 : IsChance v q) (hc : ChancesTo P b v q) {u : ∀ j, Loops (b j) → ℝ} {J : Loop → ℝ} (hu : ∀ j i, 0 ≤ u j i ∧ u j i ≤ 1)
    (hJ : ∀ l, 0 ≤ J l ∧ J l ≤ 1)
    (h : ∀ (o : Occurrence v.1.1.2) (e : ∀ j, Loops (b j)), Tendsto (fun j => ringAt (b j) (e j)) atTop (𝓝 (occurrenceLoop o)) →
      Tendsto (fun j => u j (e j)) atTop (𝓝 (J (occurrenceLoop o)))) :
    Tendsto (fun j => spread (P j) (b j) (u j)) atTop (𝓝 (total q v J)) := by
  obtain ⟨ε, hε, hε0, hM⟩ := (matching_converges_iff_tolerances _ _).1 ((collection_tendsto_iff _ _).1 hl)
  let M (j) := (match_of (lists_loops (b j)) (lists_self v.1.1.2) (hM j)).some
  let d (j) : Loops (b j) := Classical.choice (loops_nonempty (h0 j))
  let e (j) (o : Occurrence v.1.1.2) : Loops (b j) := if h : o ∈ (M j).target then ((M j).equiv.symm ⟨o,h⟩).1 else d j
  have he {j o} (h : o ∈ (M j).target) : e j o = ((M j).equiv.symm ⟨o,h⟩).1 := dite_eq_left h
  have ht (o : Occurrence v.1.1.2) : ∀ᶠ j in atTop, o ∈ (M j).target := by
    filter_upwards [hε0.eventually (gt_mem_nhds o.val.1.2)] with j hj
    by_contra h
    exact absurd ((M j).small' o h) (not_le.2 hj)
  have hi (o : Occurrence v.1.1.2) : Tendsto (fun j => ringAt (b j) (e j o)) atTop (𝓝 (occurrenceLoop o)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hε0)
    filter_upwards [ht o] with j hj
    have h := (M j).near ((M j).equiv.symm ⟨o,hj⟩)
    rw [Equiv.apply_symm_apply] at h
    rw [he hj]
    exact h
  have hinj (F : Finset (Occurrence v.1.1.2)) : ∀ᶠ j in atTop, InjOn (e j) F := by
    filter_upwards [(Finset.eventually_all F).2 fun o _ => ht o] with j hj o ho o' ho' h
    rw [he (hj o ho), he (hj o' ho')] at h
    exact congrArg Subtype.val ((M j).equiv.symm.injective (Subtype.ext h))
  exact sum_limit (fun j i => chance_nonneg _ _ i) (fun j => chance_sum (h0 j)) hu (fun o => hq _) hq1 (fun o => hJ _) e hinj
    (fun o => hc o id strictMono_id (fun j => e j o) (hi o)) (fun o _ => h o _ (hi o))

/-! Bumps on the space of loops. -/

local instance : TopologicalSpace.SeparableSpace Loop := by have := ST3.loop_polish; infer_instance

local instance : Nonempty Loop := ⟨loopOf (ContinuousMap.const _ (Classical.arbitrary _))⟩

def bump (k : ℕ × ℕ) (l : Loop) : ℝ := max 0 (1 - ((k.2 : ℝ) + 1) * dist l (TopologicalSpace.denseSeq Loop k.1))

theorem bump_continuous (k : ℕ × ℕ) : Continuous (bump k) := by unfold bump; fun_prop

theorem bump_bounds (k : ℕ × ℕ) (l : Loop) : 0 ≤ bump k l ∧ bump k l ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- A bump which is large at l and zero at finitely many other loops. -/
theorem exists_bump (l : Loop) (S : Finset Loop) (hS : l ∉ S) : ∃ k, 1 / 2 ≤ bump k l ∧ ∀ l' ∈ S, bump k l' = 0 := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ l' ∈ S, 2 * (1 / ((n : ℝ) + 1)) < dist l' l := (Finset.eventually_all S).2 fun l' hl' => by
    have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    exact h2.eventually (gt_mem_nhds (dist_pos.2 fun (e : l' = l) => hS (e ▸ hl')))
  obtain ⟨n, hn⟩ := h1.exists
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq Loop).exists_dist_lt l (show 0 < 1 / 2 * (1 / ((n : ℝ) + 1)) by positivity)
  have e : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
  refine ⟨(m,n), ?_, fun l' hl' => max_eq_left ?_⟩
  · have := mul_lt_mul_of_pos_left hm hp
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  · have h3 := hn l' hl'
    have h4 := dist_triangle_right l' l (TopologicalSpace.denseSeq Loop m)
    have h4' := dist_triangle l' (TopologicalSpace.denseSeq Loop m) l
    rw [dist_comm (TopologicalSpace.denseSeq Loop m) l] at h4'
    have : 1 / ((n : ℝ) + 1) ≤ dist l' (TopologicalSpace.denseSeq Loop m) := by nlinarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
    have := mul_le_mul_of_nonneg_left this hp.le
    dsimp only
    linarith

/-- The loops of the label far off l have little weight under a bump at l. -/
theorem bump_total (hinj : Function.Injective (occurrenceLoop (Γ := v.1.1.2))) (hq : ∀ p, 0 ≤ q p) (hq1 : IsChance v q)
    (o : Occurrence v.1.1.2) {η : ℝ} (hη : 0 < η) : ∃ k, 1 / 2 ≤ bump k (occurrenceLoop o) ∧
      total q v (bump k) ≤ q (v,occurrenceLoop o) * bump k (occurrenceLoop o) + η := by
  obtain ⟨F, hF, hoF⟩ := ((hq1.eventually (lt_mem_nhds (show 1 - η < 1 by linarith))).and (eventually_ge_atTop {o})).exists
  have ho : o ∈ F := hoF (Finset.mem_singleton_self o)
  obtain ⟨k, h1, h2⟩ := exists_bump (occurrenceLoop o) ((F.erase o).image occurrenceLoop) fun h => by
    obtain ⟨a, ha, hb⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 ha).1 (hinj hb)
  refine ⟨k, h1, ?_⟩
  have hs : Summable fun o : Occurrence v.1.1.2 => q (v,occurrenceLoop o) * bump k (occurrenceLoop o) :=
    Summable.of_nonneg_of_le (fun o => mul_nonneg (hq _) (bump_bounds _ _).1) (fun o => mul_le_of_le_one_right (hq _) (bump_bounds _ _).2) hq1.summable
  have e1 : ∑ i ∈ F, q (v,occurrenceLoop i) * bump k (occurrenceLoop i) = q (v,occurrenceLoop o) * bump k (occurrenceLoop o) :=
    Finset.sum_eq_single_of_mem o ho fun i hi hio => by
      rw [h2 _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hio, hi⟩)), mul_zero]
  have e2 : total q v (bump k) - ∑ i ∈ F, q (v,occurrenceLoop i) * bump k (occurrenceLoop i) ≤ 1 - ∑ i ∈ F, q (v,occurrenceLoop i) := by
    unfold total
    rw [← hq1.tsum_eq, ← hs.sum_add_tsum_subtype_compl F, ← hq1.summable.sum_add_tsum_subtype_compl F, add_sub_cancel_left, add_sub_cancel_left]
    exact (hs.subtype _).tsum_le_tsum (fun o => mul_le_of_le_one_right (hq _) (bump_bounds _ _).2) (hq1.summable.subtype _)
  linarith

/-- **From sums to loops.** -/
theorem links_of_sums (hl : Tendsto (fun j => loopsAt (b j)) atTop (𝓝 v.1.1.2)) (h0 : ∀ j, massAt (P j) (b j) ≠ 0) (hq : ∀ p, 0 ≤ q p)
    (hinj : Function.Injective (occurrenceLoop (Γ := v.1.1.2))) (hq1 : IsChance v q) (hc : ChancesTo P b v q)
    {u : ∀ j, Loops (b j) → ℝ} {F : Loop → ℝ} (hu : ∀ j i, 0 ≤ u j i ∧ u j i ≤ 1) (hF : ∀ l, 0 ≤ F l ∧ F l ≤ 1)
    (h : ∀ k, Tendsto (fun j => spread (P j) (b j) fun i => u j i * bump k (ringAt (b j) i)) atTop (𝓝 (total q v fun l => F l * bump k l)))
    (o : Occurrence v.1.1.2) (ho : 0 < q (v,occurrenceLoop o)) (e : ∀ j, Loops (b j))
    (he : Tendsto (fun j => ringAt (b j) (e j)) atTop (𝓝 (occurrenceLoop o))) :
    Tendsto (fun j => u j (e j)) atTop (𝓝 (F (occurrenceLoop o))) := by
  set l := occurrenceLoop o with hl'
  set a := q (v,l) with ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk, ht⟩ := bump_total hinj hq hq1 o (show 0 < a * ε / 16 by positivity)
  have hb := bump_bounds k
  have c1 : Tendsto (fun j => chanceAt (P j) (b j) (e j)) atTop (𝓝 a) := hc o id strictMono_id e he
  have c2 : Tendsto (fun j => bump k (ringAt (b j) (e j))) atTop (𝓝 (bump k l)) := ((bump_continuous k).tendsto _).comp he
  have c3 := c1.mul c2
  have c4 := sums_tendsto hl h0 hq hq1 hc (u := fun j i => bump k (ringAt (b j) i)) (fun j i => hb _) hb
    fun o e he => ((bump_continuous k).tendsto _).comp he
  -- one loop against the rest
  have one (j) : |spread (P j) (b j) (fun i => u j i * bump k (ringAt (b j) i)) -
      chanceAt (P j) (b j) (e j) * bump k (ringAt (b j) (e j)) * u j (e j)| ≤
      spread (P j) (b j) (fun i => bump k (ringAt (b j) i)) - chanceAt (P j) (b j) (e j) * bump k (ringAt (b j) (e j)) := by
    unfold spread
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e j)), ← Finset.add_sum_erase _ (fun i => chanceAt (P j) (b j) i * bump k (ringAt (b j) i))
      (Finset.mem_univ (e j)), add_sub_cancel_left,
      show chanceAt (P j) (b j) (e j) * (u j (e j) * bump k (ringAt (b j) (e j))) = chanceAt (P j) (b j) (e j) * bump k (ringAt (b j) (e j)) *
        u j (e j) by ring, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (chance_nonneg _ _ _) (mul_nonneg (hu _ _).1 (hb _).1))]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hb _).1 (hu _ _).2) (chance_nonneg _ _ _)
  have lim : |total q v (fun l => F l * bump k l) - a * bump k l * F l| ≤ total q v (bump k) - a * bump k l := by
    have s1 : Summable fun o : Occurrence v.1.1.2 => q (v,occurrenceLoop o) * bump k (occurrenceLoop o) :=
      Summable.of_nonneg_of_le (fun o => mul_nonneg (hq _) (hb _).1) (fun o => mul_le_of_le_one_right (hq _) (hb _).2) hq1.summable
    have s2 : Summable fun o : Occurrence v.1.1.2 => q (v,occurrenceLoop o) * (F (occurrenceLoop o) * bump k (occurrenceLoop o)) :=
      Summable.of_nonneg_of_le (fun o => mul_nonneg (hq _) (mul_nonneg (hF _).1 (hb _).1))
        (fun o => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hb _).1 (hF _).2) (hq _)) s1
    have e1 := s1.sum_add_tsum_subtype_compl {o}
    have e2 := s2.sum_add_tsum_subtype_compl {o}
    rw [Finset.sum_singleton] at e1 e2
    unfold total
    rw [← e1, ← e2, add_sub_cancel_left, show q (v,occurrenceLoop o) * (F (occurrenceLoop o) * bump k (occurrenceLoop o)) = a * bump k l * F l by
      simp only [ha, hl']; ring, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hq _) (mul_nonneg (hF _).1 (hb _).1))]
    exact (s2.subtype _).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hb _).1 (hF _).2) (hq _)) (s1.subtype _)
  have hδ : 0 < a * ε / 16 := by positivity
  filter_upwards [(h k).eventually (Metric.ball_mem_nhds _ hδ), c3.eventually (Metric.ball_mem_nhds _ hδ), c4.eventually (Metric.ball_mem_nhds _ hδ)]
    with j d1 d2 d3
  have d4 := one j
  rw [Real.dist_eq, abs_lt] at d1 d2 d3
  rw [abs_le] at d4 lim
  set t := chanceAt (P j) (b j) (e j) * bump k (ringAt (b j) (e j))
  have hx := hu j (e j)
  set y := u j (e j)
  have m1 : (a * bump k l - t) * y ≤ a * ε / 16 := by nlinarith [d2.1, d2.2, hx.1, hx.2]
  have m2 : -(a * ε / 16) ≤ (a * bump k l - t) * y := by nlinarith [d2.1, d2.2, hx.1, hx.2]
  have m3 : |a * bump k l * (y - F l)| ≤ 6 * (a * ε / 16) := by
    have : a * bump k l * (y - F l) = (a * bump k l - t) * y + t * y - a * bump k l * F l := by ring
    rw [this, abs_le]
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, lim.1, lim.2]
  rw [abs_mul, abs_of_nonneg (mul_nonneg ho.le (hb _).1)] at m3
  rw [Real.dist_eq]
  have m4 : a * (1 / 2) * |y - F l| ≤ a * bump k l * |y - F l| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ho.le) (abs_nonneg _)
  have m5 : a * |y - F l| ≤ a * (12 / 16 * ε) := by linarith
  have := le_of_mul_le_mul_left m5 ho
  linarith

end Sequence
end CriticalFK.P1890
