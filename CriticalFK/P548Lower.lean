import CriticalFK.P548Read
import CriticalFK.P571Codes
import CriticalFK.P703Tests
import CriticalFK.P368Lower

/-! P548: the lower comparison follows from the profiles of the tests with two small ports. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

theorem ptO_openEmbedding (O : Window) : IsOpenEmbedding (fun z : O => (pt (z : ℂ) : ST1.Sphere)) :=
  OnePoint.isOpenEmbedding_coe.comp O.isOpen.isOpenEmbedding_subtypeVal

theorem region_closure {c : RegionCode} {s t : ℝ} (h : s < t) : closure (region c s) ⊆ region c t := by
  unfold region
  have hf : {v | v ∈ c}.Finite := List.finite_toSet c
  have : closure (⋃ v ∈ {v | v ∈ c}, Metric.ball (rationalCenter v) ((v.2.2 : ℝ) + s)) =
      ⋃ v ∈ {v | v ∈ c}, closure (Metric.ball (rationalCenter v) ((v.2.2 : ℝ) + s)) := hf.closure_biUnion _
  rw [show (⋃ v ∈ c, Metric.ball (rationalCenter v) ((v.2.2 : ℝ) + s)) =
    ⋃ v ∈ {v | v ∈ c}, Metric.ball (rationalCenter v) ((v.2.2 : ℝ) + s) from rfl, this]
  exact iUnion₂_mono fun v _ => Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith))

theorem slack_anti {k l : ℕ} (h : k ≤ l) : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by simpa using h)

theorem slack_succ (k : ℕ) : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

/-- From the profiles to the comparison, lower half. No statement about the edges is needed. -/
theorem lowerAt_of_read {s : Stages} {T : ℕ → ℝ} {q : WalkChart} {d : P02.Distance q.1} {c : ℝ≥0}
    (h : LowerRead q.1 d c (prof s T)) : S17.LowerAt (det s T q) d c () := by
  intro r w K x y ⟨hr, hK, hx, hy, hav, h0, h1, hV⟩ B hB
  refine le_of_forall_lt_imp_le_of_dense fun M hM => ?_
  have hopen : IsOpen {z : q.1 × q.1 | M < (c : ℝ≥0∞) * d z} :=
    isOpen_lt continuous_const (P368.factor_continuous d c)
  obtain ⟨A, B', hA, hB', hxA, hyB, hAB⟩ := isOpen_prod_iff.1 hopen x y hM
  have he := ptO_openEmbedding q.1
  obtain ⟨a, k₁, ha, ha'⟩ := P571.exists_code (isCompact_singleton (x := (pt (x : ℂ) : ST1.Sphere))) (he.isOpenMap A hA)
    (singleton_subset_iff.2 ⟨x, hxA, rfl⟩)
  obtain ⟨b, k₂, hb, hb'⟩ := P571.exists_code (isCompact_singleton (x := (pt (y : ℂ) : ST1.Sphere))) (he.isOpenMap B' hB')
    (singleton_subset_iff.2 ⟨y, hyB, rfl⟩)
  obtain ⟨u, k₃, hu, hu'⟩ := P571.exists_code (hK.image he.continuous) he.isOpen_range (image_subset_range _ _)
  let n := P571.portTest a b u
  have hcode : testCode n = ([a, b], u, []) := P571.portTest_code a b u
  have hlen : 1 < (testCode n).1.length := by rw [hcode]; simp
  have hin : Inside q.1 n := by
    refine ⟨k₃ + 1, ?_⟩
    change closure (region (testCode n).2.1 _) ⊆ _
    rw [hcode]
    refine (region_closure (slack_succ k₃)).trans ((hu' k₃ le_rfl).trans ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  let k := max k₁ k₂
  have hport : ∀ k', k ≤ k' → ∀ x' : q.1, pt (x' : ℂ) ∈ region a (1 / ((k' : ℝ) + 1)) → x' ∈ A := fun k' hk' x' hx' => by
    obtain ⟨z, hz, hzx⟩ := ha' k' ((le_max_left _ _).trans hk') hx'
    exact he.injective hzx ▸ hz
  have hport' : ∀ k', k ≤ k' → ∀ x' : q.1, pt (x' : ℂ) ∈ region b (1 / ((k' : ℝ) + 1)) → x' ∈ B' := fun k' hk' x' hx' => by
    obtain ⟨z, hz, hzx⟩ := hb' k' ((le_max_right _ _).trans hk') hx'
    exact he.injective hzx ▸ hz
  have hlow : M ≤ (c : ℝ≥0∞) * portDistance q.1 d n k hlen := by
    unfold portDistance
    have hp0 : (tests n k).port ⟨0,zero_lt_one.trans hlen⟩ = region a (1 / ((k : ℝ) + 1)) := by
      change region ((testCode n).1[0]) _ = _
      simp only [hcode]; rfl
    have hp1 : (tests n k).port ⟨1,hlen⟩ = region b (1 / ((k : ℝ) + 1)) := by
      change region ((testCode n).1[1]) _ = _
      simp only [hcode]; rfl
    rw [hp0, hp1]
    rcases eq_or_ne (c : ℝ≥0∞) 0 with hc0 | hc0
    · rw [hc0, zero_mul] at hM; exact (not_lt_bot hM).elim
    rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
    refine le_iInf fun x' => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
    refine le_iInf fun hx' => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
    refine le_iInf fun y' => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top]
    refine le_iInf fun hy' => ?_
    exact (hAB (Set.mk_mem_prod (hport k le_rfl x' hx') (hport' k le_rfl y' hy'))).le
  refine (hlow.trans (h n hin hlen k)).trans (iSup_le fun k' => ?_)
  -- the walks are accepted from some stage on
  have hacc : ∀ᶠ m in atTop, (stageArray s T).value (r m) n k' ≤ (det s T q).cost () (r m) (w m) := by
    have s0 : (0 : ℝ) < 1 / ((k' : ℝ) + 1) := by positivity
    have hA' := (P571.region_open a (1 / ((k' : ℝ) + 1))).preimage he.continuous
    have hB'' := (P571.region_open b (1 / ((k' : ℝ) + 1))).preimage he.continuous
    have hU := (P571.region_open u (1 / ((k' : ℝ) + 1))).preimage he.continuous
    filter_upwards [h0.eventually (hA'.mem_nhds (P571.region_mono a s0.le (ha rfl))),
      h1.eventually (hB''.mem_nhds (P571.region_mono b s0.le (hb rfl))),
      hV _ hU fun z hz => P571.region_mono u s0.le (hu ⟨z, hz, rfl⟩)] with m e0 e1 e2
    refine iInf_le_of_le ⟨w m, mem_array.2 ⟨(hav m).1, (P546.reads_code (by rw [hcode]; simp) k' _).2 ?_⟩⟩ le_rfl
    change (bufferedTest (testCode n) k').Accepts _
    rw [hcode, P703.accepts_two]
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨0, 1, one_pos, i0, i1, ?_, ?_, ?_⟩
    · rw [walk_eq (hav m) i0]; exact e0
    · rw [walk_eq (hav m) i1]; exact e1
    · rintro _ ⟨t, ht, rfl⟩
      rw [walk_eq (hav m) ht]
      exact e2 ⟨⟨t, ht⟩, rfl⟩
  calc liminf (fun j => (stageArray s T).value j n k') atTop
      ≤ liminf (fun m => (stageArray s T).value (r m) n k') atTop :=
        hr.tendsto_atTop.liminf_le_liminf_comp (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ _ := liminf_le_liminf hacc

end CriticalFK.P548
