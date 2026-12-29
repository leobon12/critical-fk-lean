import CriticalFK.P1192RootLimit
import CriticalFK.P1192Transfer

/-! P1192, gap 2: the states at the two roots converge, given one key. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1192
open I01 P564

/-- Scales with a positive central perimeter and marked labels inside of the rims of the roots. -/
def RootScales (c : FiniteChartCode) (s : ChartScales) : Prop :=
  0 < blueOf c s ∧ ∀ a, IsRoot a → ∀ k, (a,k+1) ∈ c.key.marks →
    0 < markOf c a (k+1) s ∧ markOf c a (k+1) s < blueOf c s

theorem markOf_continuous (c : FiniteChartCode) (a n) : Continuous (markOf c a n) := coordinate_continuous c _

/-- Almost every limit scale is good. -/
theorem rootScales_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    {c : FiniteChartCode} (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads)
    (bound : ℕ) : ∀ᵐ z ∂limitChartMeasure p c bound, RootScales c (L.cut c z).1 := by
  have hr := root_limits h.1
  have hg := goodCut_ae h.1.1
  have gap : ∀ {u : ℕ → ℝ} {l : ℝ}, Tendsto u atTop (𝓝 l) → 0 < l → ∀ᶠ j in atTop, l / 2 ≤ u j :=
    fun hu hl => (hu.eventually (lt_mem_nhds (half_lt_self hl))).mono fun _ => le_of_lt
  have h1 : ∀ᵐ z ∂limitChartMeasure p c bound, 0 < blueOf c (L.cut c z).1 := by
    refine positive_limit h hc B bound (blueOf_continuous c) ?_
    filter_upwards [hr, hg] with ω ⟨r1,r2⟩ g
    refine ⟨_,half_pos r1,(gap (r2 [] (.inl rfl)).1 r1).mono fun j hj m hm => ?_⟩
    obtain ⟨pair,hp⟩ := (g j).1
    rw [blue_read hm hp]
    simpa [rootSize] using hj
  have h2 : ∀ a k, ∀ᵐ z ∂limitChartMeasure p c bound, IsRoot a → (a,k+1) ∈ c.key.marks →
      0 < markOf c a (k+1) (L.cut c z).1 ∧ markOf c a (k+1) (L.cut c z).1 < blueOf c (L.cut c z).1 := by
    intro a k
    by_cases ha : IsRoot a
    swap
    · exact .of_forall fun _ h => absurd h ha
    by_cases hk : (a,k+1) ∈ c.key.marks
    swap
    · exact .of_forall fun _ _ h => absurd h hk
    have e1 := positive_limit h hc B bound (markOf_continuous c a (k+1)) (by
      filter_upwards [hr] with ω ⟨r1,r2⟩
      obtain ⟨σ,hσ,ht⟩ := (r2 a ha).2 k
      refine ⟨_,half_pos (mul_pos hσ.1 r1),(gap ht (mul_pos hσ.1 r1)).mono fun j hj m _ => ?_⟩
      rwa [mark_read hk])
    have e2 := positive_limit h hc B bound ((blueOf_continuous c).sub (markOf_continuous c a (k+1))) (by
      filter_upwards [hr, hg] with ω ⟨r1,r2⟩ g
      obtain ⟨σ,hσ,ht⟩ := (r2 a ha).2 k
      have h3 : 0 < (p.limit ω).perimeter [] - σ * (p.limit ω).perimeter [] := by
        have := mul_pos (sub_pos.2 hσ.2) r1
        linarith
      refine ⟨_,half_pos h3,(gap ((r2 [] (.inl rfl)).1.sub ht) h3).mono fun j hj m hm => ?_⟩
      obtain ⟨pair,hp⟩ := (g j).1
      change _ ≤ blueOf c _ - markOf c a (k+1) _
      rw [mark_read hk, blue_read hm hp]
      simpa [rootSize] using hj)
    filter_upwards [e1, e2] with z z1 z2 _ _
    exact ⟨z1,sub_pos.1 z2⟩
  filter_upwards [h1, ae_all_iff.2 fun a => ae_all_iff.2 (h2 a)] with z z1 z2
  exact ⟨z1,fun a ha k hk => z2 a k ha hk⟩

theorem rootScales_measurable (c : FiniteChartCode) : MeasurableSet {s | RootScales c s} := by
  have hb := (blueOf_continuous c).measurable
  have hm := fun a k => (markOf_continuous c a (k+1)).measurable
  have e : {s | RootScales c s} = {s | 0 < blueOf c s} ∩ ⋂ a, ⋂ _ : IsRoot a, ⋂ k, ⋂ _ : (a,k+1) ∈ c.key.marks,
      ({s | 0 < markOf c a (k+1) s} ∩ {s | markOf c a (k+1) s < blueOf c s}) := by
    ext s
    simp [RootScales]
  rw [e]
  refine (measurableSet_lt measurable_const hb).inter ?_
  exact .iInter fun a => .iInter fun _ => .iInter fun k => .iInter fun _ =>
    (measurableSet_lt measurable_const (hm a k)).inter (measurableSet_lt (hm a k) hb)

/-- **The state at a root converges** for good scales. -/
theorem root_converges {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    {c : FiniteChartCode} (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads)
    {bound : ℕ} {s : ChartScales} (hs : RootScales c s) {a : S12.Address} (ha : IsRoot a)
    (hac : a ∈ chartCallers c) : PointConverges p c bound s (birthPoint a) := by
  have hP := h.1.1.1
  let T : ℕ → Ω → Prop := fun j ω => GoodCut (p.finite j ω)
  have hT : ∀ j, ∀ᵐ ω ∂p.law, T j ω := fun j => (goodCut_ae h.1.1).mono fun ω hω => hω j
  -- the size of a root, read from scales which tend to s
  have size : ∀ σ : ℕ → ChartScales, Tendsto σ atTop (𝓝 s) → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ z : Ω × MosaicMarks, T j z.1 → c.Realized (p.finite j z.1) (p.scale j) z.2 →
        finiteScales c (p.finite j z.1) (p.scale j) z.2 = σ j →
          |(rootSize (p.finite j z.1) a : ℝ) / p.scale j - blueOf c s| < ε := by
    intro σ hσ ε hε
    have hb : Tendsto (fun j => blueOf c (σ j)) atTop (𝓝 (blueOf c s)) :=
      ((blueOf_continuous c).tendsto s).comp hσ
    have h1 : Tendsto (fun j => |blueOf c (σ j) - blueOf c s| +
        |blueOf c (σ j)| ^ (3/4 : ℝ) * (p.scale j) ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
      have e1 := ((hb.sub_const (blueOf c s)).abs)
      have e2 := (hb.abs.rpow_const (p := (3/4 : ℝ)) (.inr (by norm_num))).mul
        ((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num)).comp hP)
      simpa using e1.add e2
    filter_upwards [h1.eventually (gt_mem_nhds hε), hP.eventually_gt_atTop 0] with j hj hPj z hz hr hσj
    obtain ⟨⟨pair,hp⟩,h0,hw⟩ := hz
    have hread := blue_read hr hp
    rw [hσj] at hread
    refine lt_of_le_of_lt ?_ hj
    have hpow : 0 ≤ |blueOf c (σ j)| ^ (3/4 : ℝ) * (p.scale j) ^ (-(1/4) : ℝ) := by positivity
    rcases ha with rfl | rfl
    · simp only [rootSize, ite_true]
      rw [← hread]
      linarith
    · have hw' : |(palmRed (p.finite j z.1) : ℝ) / p.scale j - blueOf c (σ j)| ≤
          |blueOf c (σ j)| ^ (3/4 : ℝ) * (p.scale j) ^ (-(1/4) : ℝ) := by
        rw [hread, abs_of_nonneg (by positivity : (0:ℝ) ≤ (palmBlue (p.finite j z.1) : ℝ) / p.scale j),
          ← sub_div, abs_div, abs_of_pos hPj]
        refine (div_le_div_of_nonneg_right hw hPj.le).trans (le_of_eq ?_)
        rw [Real.div_rpow (Nat.cast_nonneg _) hPj.le, div_mul_eq_mul_div, div_eq_div_iff hPj.ne' (by positivity),
          mul_assoc, ← Real.rpow_add_one hPj.ne']
        norm_num
      simp only [rootSize, List.cons_ne_self, ite_false]
      have := abs_sub_le ((palmRed (p.finite j z.1) : ℝ) / p.scale j) (blueOf c (σ j)) (blueOf c s)
      linarith
  have hb0 := hs.1
  have half : ∀ {t : ℝ}, |t - blueOf c s| < blueOf c s / 2 → blueOf c s / 2 < t := fun h => by
    have := (abs_lt.1 h).1; linarith
  refine ⟨rootFrame a (blueOf c s),hb0,⟨rootFrame_arc _ _,⟨hac,blueOf c s / 2,half_pos hb0,?_⟩,?_⟩,fun ε hε => ?_⟩
  · refine surely_of_key h hc B hT fun σ hσ => ?_
    filter_upwards [size σ hσ _ (half_pos hb0), hP.eventually_gt_atTop 0] with j hj hPj z z1 z2 z3
    obtain ⟨pair,hp⟩ := z1.1
    obtain ⟨D,d1,-,d2,-⟩ := root_caller ha hp
    refine ⟨_,d1,rfl,?_⟩
    change _ ≤ (D.filling.1 : ℝ)
    rw [d2]
    exact ((lt_div_iff₀ hPj).1 (half (hj z z1 z2 z3))).le
  · intro k hk
    change (a,k+1) ∈ c.key.marks at hk
    obtain ⟨m1,m2⟩ := hs.2 a ha k hk
    let q := markOf c a (k+1) s / blueOf c s
    have hq : 0 < q ∧ q < 1 := ⟨div_pos m1 hb0,(div_lt_one hb0).2 m2⟩
    let ε := min q (1-q) / 2
    have hε : 0 < ε := half_pos (lt_min hq.1 (sub_pos.2 hq.2))
    refine ⟨ε,hε,surely_of_key h hc B hT fun σ hσ => ?_⟩
    have hm : Tendsto (fun j => markOf c a (k+1) (σ j)) atTop (𝓝 (markOf c a (k+1) s)) :=
      ((markOf_continuous c a (k+1)).tendsto s).comp hσ
    -- a quotient close to q
    have hdiv : ContinuousAt (fun t : ℝ × ℝ => t.1 / t.2) (markOf c a (k+1) s,blueOf c s) :=
      continuousAt_fst.div continuousAt_snd hb0.ne'
    obtain ⟨η,hη,hball⟩ := Metric.continuousAt_iff.1 hdiv ε hε
    filter_upwards [size σ hσ η hη, hm.eventually (Metric.ball_mem_nhds _ hη), hP.eventually_gt_atTop 0]
      with j j1 j2 hPj z z1 z2 z3
    obtain ⟨pair,hp⟩ := z1.1
    have e1 : poolLabel (p.finite j z.1) a k =
        markOf c a (k+1) (σ j) / ((rootSize (p.finite j z.1) a : ℝ) / p.scale j) := by
      rw [root_label ha hp, ← z3, mark_read hk, div_div_div_cancel_right₀ hPj.ne']
    have e2 : |poolLabel (p.finite j z.1) a k - q| < ε := by
      rw [e1]
      refine hball (x := (_,_)) ?_
      rw [Prod.dist_eq]
      exact max_lt j2 (by rw [Real.dist_eq]; exact j1 z z1 z2 z3)
    have b1 : 2 * ε ≤ q := by dsimp only [ε]; linarith [min_le_left q (1-q)]
    have b2 : 2 * ε ≤ 1 - q := by dsimp only [ε]; linarith [min_le_right q (1-q)]
    obtain ⟨l1,l2⟩ := abs_lt.1 e2
    simp only [rootFrame]
    exact ⟨le_abs.2 (.inl (by linarith)),le_abs.2 (.inr (by linarith))⟩
  · refine surely_of_key h hc B hT fun σ hσ => ?_
    filter_upwards [size σ hσ ε hε, size σ hσ _ (half_pos hb0), hP.eventually_gt_atTop 0] with j j1 j2 hPj z z1 z2 z3
    obtain ⟨pair,hp⟩ := z1.1
    refine root_near ha hp hε ?_ (j1 z z1 z2 z3)
    have h3 := (half_pos hb0).trans (half (j2 z z1 z2 z3))
    have h4 := (div_pos_iff_of_pos_right hPj).1 h3
    exact_mod_cast h4

/-- **Gap 2.** The states at the roots which the chart names converge. -/
theorem roots_converge (B : BorelReads) :
    OnScales fun p c bound s => ∀ a, IsRoot a → a ∈ chartCallers c → PointConverges p c bound s (birthPoint a) := by
  intro Ω _ p F L h c hc bound
  refine ⟨{s | RootScales c s},?_,fun s hs a ha hac => root_converges h hc B hs ha hac⟩
  have hm : Measurable fun z => (L.cut c z).1 := measurable_fst.comp (h.2.2.2.2.1 c)
  exact (ae_map_iff hm.aemeasurable (rootScales_measurable c)).2 (rootScales_ae h hc B bound)

#print axioms roots_converge
end CriticalFK.P1192
