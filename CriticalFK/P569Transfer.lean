import CriticalFK.P570LowerValues
import CriticalFK.P373Certificate
import CriticalFK.P363Joining
import CriticalFK.P548Det
import CriticalFK.I01DefsActualSupport

/-! P569: a sequence of walks of one sample which stays in a region gives a certificate of another sample with the
same lower profiles in that region. Only the buffered minimal costs of the second sample are used. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01 P570

variable {Ω : Type} [MeasurableSpace Ω]

abbrev emb := P502.chartEmbedding prototypeChart

/-- The lower profiles of the tests with support in V agree. -/
def SameLower (x : OrdinaryData Ω) (ξ : ℝ) (V : Set ℂ) (ω ω' : Ω) : Prop :=
  ∀ q, testSupport q ⊆ V → (x.observations ξ 0 ω').lowerProfile q = (x.observations ξ 0 ω).lowerProfile q

theorem slack_real (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity

omit [MeasurableSpace Ω] in
/-- Protection by thickenings along a subsequence. -/
theorem protected_of_near {O : Window} {W : ℕ → Type*} {E : S17.PassageData Ω O W} {ω : Ω} {r : ℕ → ℕ}
    (hr : StrictMono r) {w : (n : ℕ) → W (r n)} {K : Set O} (hK : IsCompact K) {a b : O} (ha : a ∈ K) (hb : b ∈ K)
    (hav : ∀ n, E.available ω (r n) (w n)) (h0 : ∀ n, dist (E.draw ω (r n) (w n) 0) a < 1 / ((n:ℝ) + 1))
    (h1 : ∀ n, dist (E.draw ω (r n) (w n) 1) b < 1 / ((n:ℝ) + 1))
    (hV : ∀ n, range (E.draw ω (r n) (w n)) ⊆ Metric.thickening (1 / ((n:ℝ) + 1)) K) :
    S17.Protected E ω r w K a b := by
  have hs : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hr, hK, ha, hb, hav, ?_, ?_, fun V hVo hKV => ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h0 n).le) hs)
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 n).le) hs)
  · obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hVo hKV
    filter_upwards [hs.eventually (gt_mem_nhds hδ)] with n hn
    exact (hV n).trans ((Metric.thickening_mono hn.le K).trans hsub)

/-- Every tested cost converges along the extraction. -/
def Settled (x : OrdinaryData Ω) (ξ : ℝ) (ω : Ω) : Prop :=
  ∀ q k, Tendsto (fun j => (x.observations ξ 0 ω).value j q k) atTop
    (𝓝 (liminf (fun j => (x.observations ξ 0 ω).value j q k) atTop))

theorem transfer {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {ω ω' : Ω}
    (hn : x.NormalizedComparison 0 ω) (hA : Settled x ξ ω)
    (hE : (x.passage ξ 0).WalkLaws) {V : Set ℂ} (hV : IsOpen V) (hs : SameLower x ξ V ω ω')
    {r : ℕ → ℕ} {w : ℕ → WalkCode} {K : Set prototypeChart.1} {a b : prototypeChart.1}
    (hP : S17.Protected (x.passage ξ 0) ω' r w K a b) (hKV : ∀ z ∈ K, z.1 ∈ V) {t : ℝ≥0}
    (ht : liminf (fun n => (x.passage ξ 0).cost ω' (r n) (w n)) atTop ≤ t) :
    S17.ProtectedCertificate (x.passage ξ 0) ω K a b t := by
  have hem := P502.chartEmbedding_open prototypeChart
  obtain ⟨hr, hK, ha, hb, hav, h0, h1, hrange⟩ := hP
  refine (P363.certificate_iff_free hE ω K a b t).2 ⟨hK, ha, hb, fun V' hV' hKV' ε η hε hη => ?_⟩
  · have hs0 : (0:ℝ) < ε := hε
    -- an open neighbourhood with compact closure inside the region
    obtain ⟨U, hUo, hKU, hUc, hUs⟩ : ∃ U : Set prototypeChart.1, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧
        closure U ⊆ V' ∩ Subtype.val ⁻¹' V := by
      have : LocallyCompactSpace prototypeChart.1 := prototypeChart.1.isOpen.locallyCompactSpace
      obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK
        (hV'.inter (hV.preimage continuous_subtype_val))
        (subset_inter hKV' hKV)
      exact ⟨interior L, isOpen_interior, h1, hL.of_isClosed_subset isClosed_closure
        (closure_minimal interior_subset hL.isClosed), (closure_minimal interior_subset hL.isClosed).trans h2⟩
    obtain ⟨c₀, a0, b0⟩ := code_margin (isCompact_singleton (x := emb a))
      (hem.isOpenMap _ (Metric.isOpen_ball (x := a) (ε := (ε:ℝ))))
      (singleton_subset_iff.2 ⟨a, Metric.mem_ball_self hs0, rfl⟩)
    obtain ⟨c₁, a1, b1⟩ := code_margin (isCompact_singleton (x := emb b))
      (hem.isOpenMap _ (Metric.isOpen_ball (x := b) (ε := (ε:ℝ))))
      (singleton_subset_iff.2 ⟨b, Metric.mem_ball_self hs0, rfl⟩)
    obtain ⟨D, a2, b2⟩ := code_margin (hK.image hem.continuous) (hem.isOpenMap _ hUo) (image_mono hKU)
    obtain ⟨k, ⟨k0, k1⟩, k2⟩ := ((b0.and b1).and b2).exists
    have hself (s : ST1.Sphere) : dist s s < slack k := by rw [dist_self]; exact slack_pos k
    set q := pairTest c₀ c₁ D
    -- the support of the test is in the region
    have hsupp : testSupport q ⊆ V := by
      have e1 : (tests q k).confinement = region D (slack k) := by
        have h0 : testCode q = visitCode 1 (portCode c₀ c₁) (fun _ => D) D := by simp [testCode, q, pairTest, visitTest]
        change (bufferedTest (testCode q) k).confinement = _
        rw [h0]; rfl
      refine (iInter_subset _ k).trans ?_
      rw [e1]
      have h2 : pt ⁻¹' region D (slack k) ⊆ Subtype.val '' closure U := by
        intro z hz
        obtain ⟨u, hu, he⟩ := k2 _ hz _ (hself _)
        have : u.1 = z := OnePoint.coe_injective he
        exact ⟨u, subset_closure hu, this⟩
      refine (closure_minimal h2 (hUc.image continuous_subtype_val).isClosed).trans ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (hUs hu).2
    -- the test is cheap for the first sample at every level
    have hlow : (x.observations ξ 0 ω').lowerProfile q ≤ t := by
      refine iSup_le fun l => ?_
      have hpos := (slack_pos l).le
      have onh {e : RegionCode} : IsOpen (emb ⁻¹' region e (slack l)) :=
        (P571.region_open _ _).preimage hem.continuous
      have h3 : ∀ᶠ m in atTop, (x.observations ξ 0 ω').value (r m) q l ≤ (x.passage ξ 0).cost ω' (r m) (w m) := by
        filter_upwards [h0.eventually (onh.mem_nhds (P571.region_mono c₀ hpos (a0 rfl))),
          h1.eventually (onh.mem_nhds (P571.region_mono c₁ hpos (a1 rfl))),
          hrange _ (onh (e := D)) (fun u hu => P571.region_mono D hpos (a2 ⟨u, hu, rfl⟩))] with m g0 g1 g2
        have draw (s : unitInterval) : emb (walkDraw (x.finite 0 (r m) ω').2.1 (w m) prototypeChart s) =
            walkPoint (x.finite 0 (r m) ω').2.1 (w m) s := by
          exact (P502.walkDraw_embedded _ _ _ _).trans (dite_eq_left (hav m).2)
        refine value_le (hav m).1 ((reads_iff _ _ _ _ l _).2 ((pair_iff c₀ c₁ D l _).2 ⟨0, 1, one_pos, by simp, by simp, ?_, ?_, fun s hs => ?_⟩))
        · exact draw 0 ▸ g0
        · exact draw 1 ▸ g1
        · exact draw ⟨s, hs⟩ ▸ g2 ⟨⟨s, hs⟩, rfl⟩
      have h4 : liminf (fun j => (x.observations ξ 0 ω').value j q l) atTop ≤
          liminf (fun m => (x.observations ξ 0 ω').value (r m) q l) atTop := by
        have := liminf_le_liminf_of_le (u := fun j => (x.observations ξ 0 ω').value j q l)
          (hr.tendsto_atTop : map r atTop ≤ atTop)
        exact this
      exact (h4.trans (liminf_le_liminf h3)).trans ht
    rw [hs q hsupp] at hlow
    have h5 : liminf (fun j => (x.observations ξ 0 ω).value j q k) atTop < (t : ℝ≥0∞) + η :=
      ((le_iSup (fun k => liminf (fun j => (x.observations ξ 0 ω).value j q k) atTop) k).trans hlow).trans_lt
        (ENNReal.lt_add_right ENNReal.coe_ne_top (by exact_mod_cast hη.ne'))
    filter_upwards [(hA q k).eventually (gt_mem_nhds h5), fine_eventually hn (slack_pos k)] with j hj hfine
    obtain ⟨w, w1, w2, w3⟩ := lt_value hj
    obtain ⟨s, u, s1, s2, s3, s4, s5, s6⟩ := (pair_iff c₀ c₁ D k _).1 w2.1
    obtain ⟨w', e1, e2, σ, o1, o2, o3, o4, o5⟩ := subwalk w1 (slack_pos k) hfine one_pos (τ := ![s, u])
      (by
        intro e f hef
        fin_cases e <;> fin_cases f
        · exact le_rfl
        · exact s1.le
        · exact absurd hef (by decide)
        · exact le_rfl)
      (by intro e; fin_cases e <;> assumption)
    have hin (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : walkPoint (x.finite 0 j ω).2.1 w' v ∈ emb '' U := by
      obtain ⟨v', hv', hd⟩ := o5 0 v ⟨by change σ 0 ≤ v; rw [o2]; exact hv.1, by
        change v ≤ σ (Fin.last 1); rw [o3]; exact hv.2⟩
      exact k2 _ (s6 v' ⟨s2.1.trans hv'.1, le_trans hv'.2 s3.2⟩) _ hd
    have hav' : walkAvailable (x.finite 0 j ω).2.1 w' prototypeChart :=
      available_of e1 fun v hv => image_subset_range _ _ (hin v hv)
    have draw (s : unitInterval) : emb ((x.passage ξ 0).draw ω j w' s) = walkPoint (x.finite 0 j ω).2.1 w' s := by
      exact (P502.walkDraw_embedded _ _ _ _).trans (dite_eq_left hav'.2)
    have back {A : Set prototypeChart.1} {s : unitInterval} (h : walkPoint (x.finite 0 j ω).2.1 w' s ∈ emb '' A) :
        (x.passage ξ 0).draw ω j w' s ∈ A := by
      rw [← draw s] at h
      exact (hem.injective.mem_set_image).1 h
    have d0 := o4 0
    have d1 := o4 (Fin.last 1)
    rw [o2] at d0
    rw [o3] at d1
    refine ⟨w', hav', back (s := 0) (k0 _ s4 _ d0), back (s := 1) (k1 _ s5 _ d1), ?_,
      (cost_mono hx ξ 0 ω j e2).trans w3.le⟩
    rintro _ ⟨s, rfl⟩
    exact (hUs (subset_closure (back (hin s s.2)))).1

#print axioms transfer
end CriticalFK.P569
