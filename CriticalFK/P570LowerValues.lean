import CriticalFK.P570Upper
import CriticalFK.P368Lower

/-! P570: the lower comparison is a statement about the limits of the tested minimal costs with two ports. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- The test with two ports and one confinement. -/
def portCode (c₀ c₁ : RegionCode) (i : ℕ) : RegionCode := if i = 0 then c₀ else c₁

def pairTest (c₀ c₁ D : RegionCode) : ℕ := visitTest 1 (portCode c₀ c₁) (fun _ => D) D

theorem pair_iff (c₀ c₁ D : RegionCode) (k : ℕ) (f : ℝ → ST1.Sphere) :
    (tests (pairTest c₀ c₁ D) k).Accepts f ↔ ∃ s t : ℝ, s < t ∧ s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      f s ∈ region c₀ (slack k) ∧ f t ∈ region c₁ (slack k) ∧ ∀ u ∈ Icc (0 : ℝ) 1, f u ∈ region D (slack k) := by
  rw [pairTest, accepts_iff]
  constructor
  · rintro ⟨v, h1, h2, h3, -⟩
    exact ⟨v 0, v 1, h1 0 one_pos, (h2 0 zero_le_one).1, (h2 1 le_rfl).1, (h2 0 zero_le_one).2, (h2 1 le_rfl).2, h3⟩
  · rintro ⟨s, t, h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun i => if i = 0 then s else t, fun i hi => ?_, fun i hi => ?_, h6, fun i hi u hu => ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using h1
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨h2, h4⟩
      · exact ⟨h3, h5⟩
    · obtain rfl : i = 0 := by omega
      exact h6 u ⟨h2.1.trans hu.1, le_trans hu.2 h3.2⟩

/-- The lower comparison in terms of the limits v of the tested costs. -/
def LowerValues (q : WalkChart) (d : P02.Distance q.1) (c : ℝ≥0) (v : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (c₀ c₁ D : RegionCode) (k : ℕ) (a : ℚ),
    closure (region D (slack k)) ⊆ range (P502.chartEmbedding q) →
    (∀ x y : q.1, P502.chartEmbedding q x ∈ region c₀ (slack k) → P502.chartEmbedding q y ∈ region c₁ (slack k) →
      ENNReal.ofReal a ≤ (c : ℝ≥0∞) * d (x, y)) →
    ENNReal.ofReal a ≤ v (pairTest c₀ c₁ D) k

variable {Ω : Type} [MeasurableSpace Ω]

theorem protected_of {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {r : ℕ → ℕ} (hr : StrictMono r)
    {w : ℕ → WalkCode} {K : Set ST1.Sphere} (hK : IsClosed K)
    (hKr : K ⊆ range (P502.chartEmbedding prototypeChart))
    (hav : ∀ n, walkAvailable (x.finite i (r n) ω).2.1 (w n) prototypeChart)
    (hc : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ K, dist (walkPoint (x.finite i (r n) ω).2.1 (w n) s) z < slack n)
    {a b : prototypeChart.1} (ha : Tendsto (fun n => walkDraw (x.finite i (r n) ω).2.1 (w n) prototypeChart 0) atTop (𝓝 a))
    (hb : Tendsto (fun n => walkDraw (x.finite i (r n) ω).2.1 (w n) prototypeChart 1) atTop (𝓝 b))
    (haK : P502.chartEmbedding prototypeChart a ∈ K) (hbK : P502.chartEmbedding prototypeChart b ∈ K) :
    S17.Protected (x.passage ξ i) ω r w (P502.chartEmbedding prototypeChart ⁻¹' K) a b := by
  have hem := P502.chartEmbedding_open prototypeChart
  refine ⟨hr, hem.isInducing.isCompact_preimage_iff hKr |>.2 hK.isCompact, haK, hbK, hav, ha, hb,
    fun V hV hKV => ?_⟩
  obtain ⟨δ, hδ, hs⟩ := hK.isCompact.exists_thickening_subset_open (hem.isOpenMap V hV) (fun z hz => by
    obtain ⟨y, rfl⟩ := hKr hz
    exact ⟨y, hKV hz, rfl⟩)
  filter_upwards [slack_eventually hδ] with n hn
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, hz, hd⟩ := hc n t t.2
  obtain ⟨y, hy, he⟩ := hs (Metric.mem_thickening_iff.2 ⟨z, hz, hd.trans hn⟩)
  have h1 : P502.chartEmbedding prototypeChart (walkDraw (x.finite i (r n) ω).2.1 (w n) prototypeChart t) =
      walkPoint (x.finite i (r n) ω).2.1 (w n) t := by
    rw [P502.walkDraw_embedded, dite_eq_left (hav n).2]
  rw [← h1] at he
  exact hem.injective he ▸ hy

theorem lowerAt_iff {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {i : ℤ} {ω : Ω}
    (hn : x.NormalizedComparison i ω) {v : ℕ → ℕ → ℝ≥0∞}
    (hv : ∀ q k, Tendsto (fun j => (x.observations ξ i ω).value j q k) atTop (𝓝 (v q k)))
    (d : P02.Distance prototypeChart.1) (c : ℝ≥0) :
    S17.LowerAt (x.passage ξ i) d c ω ↔ LowerValues prototypeChart d c v := by
  have hem := P502.chartEmbedding_open prototypeChart
  constructor
  · intro h c₀ c₁ D k a hD hcd
    by_contra hlt
    obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
    set K := closure (region D (slack k)) with hK
    -- walks with one more error 1/(n+1), along a subsequence
    have key : ∀ n : ℕ, ∀ᶠ j in atTop, ∃ (w : WalkCode) (y z : prototypeChart.1),
        walkAvailable (x.finite i j ω).2.1 w prototypeChart ∧ (x.passage ξ i).cost ω j w ≤ b ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ K, dist (walkPoint (x.finite i j ω).2.1 w s) u < slack n) ∧
        P502.chartEmbedding prototypeChart y ∈ region c₀ (slack k) ∩ K ∧
        P502.chartEmbedding prototypeChart z ∈ region c₁ (slack k) ∩ K ∧
        dist (walkPoint (x.finite i j ω).2.1 w 0) (P502.chartEmbedding prototypeChart y) < slack n ∧
        dist (walkPoint (x.finite i j ω).2.1 w 1) (P502.chartEmbedding prototypeChart z) < slack n := by
      intro n
      obtain ⟨δ, hδ, hs⟩ := isClosed_closure.isCompact.exists_thickening_subset_open hem.isOpen_range hD
      have hε : 0 < min δ (slack n) := lt_min hδ (slack_pos n)
      filter_upwards [(hv _ k).eventually (gt_mem_nhds hb1), fine_eventually hn hε] with j hj hfine
      obtain ⟨w, w1, w2, w3⟩ := lt_value hj
      obtain ⟨s, t, a1, a2, a3, a4, a5, a6⟩ := (pair_iff c₀ c₁ D k _).1 w2.1
      obtain ⟨w', b1, b2, σ, s1, s2, s3, s4, s5⟩ := subwalk w1 hε hfine one_pos (τ := ![s, t])
        (by
          intro e f hef
          fin_cases e <;> fin_cases f
          · exact le_rfl
          · exact a1.le
          · exact absurd hef (by decide)
          · exact le_rfl)
        (by intro e; fin_cases e <;> assumption)
      have hin (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ z ∈ K, dist (walkPoint (x.finite i j ω).2.1 w' u) z <
          min δ (slack n) := by
        obtain ⟨u', hu', hd⟩ := s5 0 u ⟨by change σ 0 ≤ u; rw [s2]; exact hu.1, by
          change u ≤ σ (Fin.last 1); rw [s3]; exact hu.2⟩
        exact ⟨_, subset_closure (a6 u' ⟨a2.1.trans hu'.1, le_trans hu'.2 a3.2⟩), hd⟩
      have hav : walkAvailable (x.finite i j ω).2.1 w' prototypeChart := by
        refine available_of b1 fun u hu => ?_
        obtain ⟨z, hz, hd⟩ := hin u hu
        exact hs (Metric.mem_thickening_iff.2 ⟨z, hz, hd.trans_le (min_le_left _ _)⟩)
      obtain ⟨y, hy⟩ := hD (subset_closure (a6 s a2))
      obtain ⟨z, hz⟩ := hD (subset_closure (a6 t a3))
      have d0 := (s4 0).trans_le (min_le_right _ _)
      have d1 := (s4 (Fin.last 1)).trans_le (min_le_right _ _)
      rw [s2] at d0
      rw [s3] at d1
      refine ⟨w', y, z, hav, (cost_mono hx ξ i ω j b2).trans w3.le, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨z, hz, hd⟩ := hin u hu
        exact ⟨z, hz, hd.trans_le (min_le_right _ _)⟩
      · exact hy ▸ ⟨a4, subset_closure (a6 s a2)⟩
      · exact hz ▸ ⟨a5, subset_closure (a6 t a3)⟩
      · exact hy ▸ d0
      · exact hz ▸ d1
    obtain ⟨r, hr, hw⟩ := extraction_forall_of_eventually key
    choose w y z e1 e2 e3 e4 e5 e6 e7 using hw
    have hKc : IsCompact (P502.chartEmbedding prototypeChart ⁻¹' K) :=
      (hem.isInducing.isCompact_preimage_iff hD).2 isClosed_closure.isCompact
    obtain ⟨⟨y0, z0⟩, hyz, l, hl, hlim⟩ := (hKc.prod hKc).tendsto_subseq (x := fun n => (y n, z n))
      fun n => ⟨(e4 n).2, (e5 n).2⟩
    have ly : Tendsto (fun n => y (l n)) atTop (𝓝 y0) := (continuous_fst.tendsto _).comp hlim
    have lz : Tendsto (fun n => z (l n)) atTop (𝓝 z0) := (continuous_snd.tendsto _).comp hlim
    have hsl : Tendsto (fun n => slack (l n)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hl.tendsto_atTop
    have hlsl (n : ℕ) : slack (l n) ≤ slack n := by
      have : (n : ℝ) ≤ l n := by exact_mod_cast hl.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have draw (n : ℕ) (s : unitInterval) : P502.chartEmbedding prototypeChart
        (walkDraw (x.finite i (r n) ω).2.1 (w n) prototypeChart s) = walkPoint (x.finite i (r n) ω).2.1 (w n) s := by
      rw [P502.walkDraw_embedded, dite_eq_left (e1 n).2]
    have ends {u : ℕ → prototypeChart.1} {u0 : prototypeChart.1} {s : unitInterval}
        (hu : Tendsto (fun n => u (l n)) atTop (𝓝 u0))
        (hd : ∀ n, dist (walkPoint (x.finite i (r n) ω).2.1 (w n) s) (P502.chartEmbedding prototypeChart (u n)) < slack n) :
        Tendsto (fun n => walkDraw (x.finite i (r (l n)) ω).2.1 (w (l n)) prototypeChart s) atTop (𝓝 u0) := by
      refine hem.isInducing.tendsto_nhds_iff.2 ?_
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using hsl.add (tendsto_iff_dist_tendsto_zero.1 ((hem.continuous.tendsto u0).comp hu))))
      refine (dist_triangle _ (P502.chartEmbedding prototypeChart (u (l n))) _).trans (add_le_add ?_ le_rfl)
      rw [Function.comp_apply, draw]
      exact (hd (l n)).le
    have hp : S17.Protected (x.passage ξ i) ω (r ∘ l) (fun n => w (l n)) (P502.chartEmbedding prototypeChart ⁻¹' K) y0 z0 :=
      protected_of (hr.comp hl) isClosed_closure hD (fun n => e1 (l n)) (fun n s hs => by
        obtain ⟨u, hu, hd⟩ := e3 (l n) s hs
        exact ⟨u, hu, hd.trans_le (hlsl n)⟩) (ends (s := 0) ly e6) (ends (s := 1) lz e7) hyz.1 hyz.2
    have h1 := h _ _ _ _ _ hp b (Eventually.of_forall fun n => e2 (l n))
    have h2 : liminf (fun n => (x.passage ξ i).cost ω ((r ∘ l) n) (w (l n))) atTop ≤ b :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun n => e2 (l n))
    have h3 : ENNReal.ofReal a ≤ (c : ℝ≥0∞) * d (y0, z0) :=
      ge_of_tendsto' (((P368.factor_continuous d c).tendsto (y0, z0)).comp (ly.prodMk_nhds lz))
        fun n => hcd _ _ (e4 (l n)).1 (e5 (l n)).1
    exact absurd (h3.trans (h1.trans h2)) (not_le.2 hb2)
  · intro h r w K y z hp B _
    obtain ⟨hr, hK, hy, hz, hav, h0, h1, hV⟩ := hp
    by_contra hlt
    obtain ⟨a, -, ha1, ha2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
    have ho : IsOpen {p : prototypeChart.1 × prototypeChart.1 | ENNReal.ofReal a < (c : ℝ≥0∞) * d p} :=
      isOpen_lt continuous_const (P368.factor_continuous d c)
    obtain ⟨U0, U1, hU0, hU1, hy0, hz1, hsub⟩ := isOpen_prod_iff.1 ho y z ha2
    obtain ⟨V, hVo, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
    obtain ⟨c₀, a0, b0⟩ := code_margin (isCompact_singleton (x := P502.chartEmbedding prototypeChart y))
      (hem.isOpenMap _ hU0) (singleton_subset_iff.2 ⟨y, hy0, rfl⟩)
    obtain ⟨c₁, a1, b1⟩ := code_margin (isCompact_singleton (x := P502.chartEmbedding prototypeChart z))
      (hem.isOpenMap _ hU1) (singleton_subset_iff.2 ⟨z, hz1, rfl⟩)
    obtain ⟨D, a2, b2⟩ := code_margin (hK.image hem.continuous) (hem.isOpenMap _ hVo) (image_mono hKV)
    obtain ⟨k, ⟨k0, k1⟩, k2⟩ := ((b0.and b1).and b2).exists
    have hself (s : ST1.Sphere) : dist s s < slack k := by rw [dist_self]; exact slack_pos k
    have hD : closure (region D (slack k)) ⊆ range (P502.chartEmbedding prototypeChart) := by
      have h2 : region D (slack k) ⊆ P502.chartEmbedding prototypeChart '' closure V := fun s hs =>
        image_mono subset_closure (k2 s hs s (hself s))
      exact (closure_minimal h2 (hVc.image hem.continuous).isClosed).trans (image_subset_range _ _)
    have h2 := h c₀ c₁ D k a hD fun u u' hu hu' => by
      obtain ⟨t, ht, e⟩ := k0 _ hu _ (hself _)
      obtain ⟨t', ht', e'⟩ := k1 _ hu' _ (hself _)
      obtain rfl := hem.injective e
      obtain rfl := hem.injective e'
      exact (hsub (mk_mem_prod ht ht')).le
    have hpos := (slack_pos k).le
    have open_nhds {e : RegionCode} : IsOpen (P502.chartEmbedding prototypeChart ⁻¹' region e (slack k)) :=
      (P571.region_open _ _).preimage hem.continuous
    have h3 : ∀ᶠ n in atTop, (x.observations ξ i ω).value (r n) (pairTest c₀ c₁ D) k ≤
        (x.passage ξ i).cost ω (r n) (w n) := by
      filter_upwards [h0.eventually (open_nhds.mem_nhds (P571.region_mono c₀ hpos (a0 rfl))),
        h1.eventually (open_nhds.mem_nhds (P571.region_mono c₁ hpos (a1 rfl))),
        hV _ (open_nhds (e := D)) (fun u hu => P571.region_mono D hpos (a2 ⟨u, hu, rfl⟩))] with n g0 g1 g2
      have draw (s : unitInterval) : P502.chartEmbedding prototypeChart
          (walkDraw (x.finite i (r n) ω).2.1 (w n) prototypeChart s) =
            walkPoint (x.finite i (r n) ω).2.1 (w n) s := by
        rw [P502.walkDraw_embedded, dite_eq_left (hav n).2]
      refine value_le (hav n).1 ((reads_iff _ _ _ _ k _).2 ((pair_iff c₀ c₁ D k _).2 ⟨0, 1, one_pos, by simp, by simp, ?_, ?_, fun s hs => ?_⟩))
      · exact draw 0 ▸ g0
      · exact draw 1 ▸ g1
      · exact draw ⟨s, hs⟩ ▸ g2 ⟨⟨s, hs⟩, rfl⟩
    have h4 := ((hv (pairTest c₀ c₁ D) k).comp hr.tendsto_atTop).liminf_eq
    have h5 := liminf_le_liminf h3
    exact absurd (h2.trans (h4.symm.le.trans h5)) (not_le.2 ha1)

end CriticalFK.P570

#print axioms CriticalFK.P570.lowerAt_iff
