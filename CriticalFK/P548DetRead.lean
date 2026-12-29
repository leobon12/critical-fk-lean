import CriticalFK.P548Det

/-! P548: the lower comparison in a large chart gives the profiles of the tests inside a small one. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- From the comparison to the profiles, lower half, with the internal distance of the smaller window. -/
theorem lower_read {s : Stages} {T : ℕ → ℝ} (hT : ∀ j, 0 < T j) (hs : FineWalks s) {Q : WalkChart}
    {d' : P02.Distance Q.1} (hd' : P02.IsLocalLengthMetric d') {c : ℝ≥0} (hc : 0 < c)
    (h : S17.LowerAt (det s T Q) d' c ()) {O : Window} (hO : (O : Set ℂ) ⊆ Q.1) (hOc : IsCompact (closure (O : Set ℂ)))
    {d : P02.Distance O}
    (hd : ∀ x y : O, P02.internalDistance d' {z | z.1 ∈ (O : Set ℂ)} ⟨x, hO x.2⟩ ⟨y, hO y.2⟩ = d (x, y)) :
    LowerRead O d c (prof s T) := by
  rintro n ⟨k₀, hk₀⟩ hlen k
  by_contra hcon
  obtain ⟨B, hB1, hB2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hcon)
  have he := ptO_openEmbedding Q.1
  let sl : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let κ : ℕ → ℕ := fun m => k + k₀ + m + 1
  let conf : ℕ → Set ST1.Sphere := fun m => closure (tests n (k₀ + m)).confinement
  have hconf : ∀ l m, l ≤ m → conf m ⊆ conf l := fun l m h =>
    closure_mono (P571.region_mono _ (slack_anti (by omega)))
  -- choose cheap walks
  have hfreq : ∀ m, ∃ᶠ j in atTop, (stageArray s T).value j n (κ m) < B ∧
      ∀ w : WalkCode, w.Valid (s j).2 → ∀ a < w.steps.length,
        ∀ t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
        ∀ t' ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
          dist (walkPoint (s j).2 w t) (walkPoint (s j).2 w t') ≤ sl m := fun m => by
    have h1 : liminf (fun j => (stageArray s T).value j n (κ m)) atTop < B :=
      (le_iSup (fun k => liminf (fun j => (stageArray s T).value j n k) atTop) (κ m)).trans_lt hB1
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) h1).and_eventually (hs (sl m) (by positivity))
  obtain ⟨r, hr, hrp⟩ := extraction_forall_of_frequently hfreq
  have hex : ∀ m, ∃ w : WalkCode, walkAvailable (s (r m)).2 w Q ∧
      range (fun t : unitInterval => walkPoint (s (r m)).2 w t) ⊆ (tests n (κ m)).confinement ∧
      (det s T Q).cost () (r m) w < B ∧
      (∃ z ∈ (tests n (κ m)).port ⟨0, zero_lt_one.trans hlen⟩, dist (walkPoint (s (r m)).2 w 0) z ≤ sl m) ∧
      ∃ z ∈ (tests n (κ m)).port ⟨1, hlen⟩, dist (walkPoint (s (r m)).2 w 1) z ≤ sl m := fun m => by
    obtain ⟨h1, h2⟩ := hrp m
    obtain ⟨⟨w, hw⟩, hwc⟩ := iInf_lt_iff.1 h1
    obtain ⟨hv, ⟨v, hvis, hp, hcf, -⟩, -⟩ := mem_array.1 hw
    have h01 : (⟨0, zero_lt_one.trans hlen⟩ : Fin (tests n (κ m)).ports) < ⟨1, hlen⟩ := Nat.zero_lt_one
    obtain ⟨a, b, hab, hb, e0, e1⟩ := cut_two hv (by positivity) (h2 w hv) (hp _).1 (hp _).1 (hvis h01)
    have hav : walkAvailable (s (r m)).2 w Q := available_of_range hv fun t ht => by
      obtain ⟨z, hz, hz'⟩ := hk₀ (hconf 0 (k + m + 1) (Nat.zero_le _)
        (subset_closure (by
          have := hcf ⟨t, ht, rfl⟩
          change _ ∈ region _ _ at this ⊢
          exact P571.region_mono _ (slack_anti (by change k₀ + (k + m + 1) ≤ k + k₀ + m + 1; omega)) this)))
      exact ⟨⟨z, hO hz⟩, hz'⟩
    refine ⟨w.part a b, P896.part_available hav hab hb, ?_, lt_of_le_of_lt ?_ hwc,
      ⟨_, (hp ⟨0, zero_lt_one.trans hlen⟩).2, ?_⟩, _, (hp ⟨1, hlen⟩).2, ?_⟩
    · rintro _ ⟨t, rfl⟩
      dsimp only
      rw [P896.walkPoint_part hv hab hb t]
      exact hcf ⟨_, (P896.cutTime w a b t).2, rfl⟩
    · change ENNReal.ofReal (((w.part a b).steps.length : ℝ) / T (r m)) ≤ ENNReal.ofReal ((w.steps.length : ℝ) / T (r m))
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (hT _).le)
      rw [P896.part_length w hb]
      exact_mod_cast (Nat.sub_le b a).trans hb
    · have := P896.walkPoint_part hv hab hb 0
      rw [Set.Icc.coe_zero] at this
      rw [this]; exact e0
    · have := P896.walkPoint_part hv hab hb 1
      rw [Set.Icc.coe_one] at this
      rw [this]; exact e1
  choose w hav hran hcost hz0 hz1 using hex
  choose z0 hz0p hz0d using hz0
  choose z1 hz1p hz1d using hz1
  -- compact protections
  let K : ℕ → Set Q.1 := fun l => (fun z : Q.1 => (pt (z : ℂ) : ST1.Sphere)) ⁻¹' conf l
  have hKO : ∀ l, K l ⊆ {z | z.1 ∈ (O : Set ℂ)} := fun l z hz => by
    obtain ⟨z', hz', e⟩ := hk₀ (hconf 0 l (Nat.zero_le l) hz)
    have e' : z' = (z : ℂ) := OnePoint.coe_injective e
    change (z : ℂ) ∈ (O : Set ℂ)
    rw [← e']; exact hz'
  have hKc : ∀ l, IsCompact (K l) := fun l => he.isInducing.isCompact_preimage' (isClosed_closure.isCompact) fun z hz => by
    obtain ⟨z', hz', e⟩ := hk₀ (hconf 0 l (Nat.zero_le l) hz)
    exact ⟨⟨z', hO hz'⟩, e⟩
  have hKd : Directed (· ⊇ ·) K := directed_of_isDirected_le fun l m h => preimage_mono (hconf l m h)
  have hdK : ∀ m l, l ≤ m → range (walkDraw (s (r m)).2 (w m) Q) ⊆ K l := by
    rintro m l hl _ ⟨t, rfl⟩
    change pt _ ∈ conf l
    rw [show (pt ((walkDraw (s (r m)).2 (w m) Q t : Q.1) : ℂ) : ST1.Sphere) = walkPoint (s (r m)).2 (w m) t from
      P896.draw_spec (hav m) t]
    refine subset_closure ?_
    have := hran m ⟨t, rfl⟩
    change _ ∈ region _ _ at this ⊢
    exact P571.region_mono _ (slack_anti (by change k₀ + l ≤ k + k₀ + m + 1; omega)) this
  obtain ⟨x, hx, φ, hφ, hxl⟩ := (hKc 0).tendsto_subseq (x := fun m => walkDraw (s (r m)).2 (w m) Q 0)
    fun m => hdK m 0 (Nat.zero_le m) ⟨0, rfl⟩
  obtain ⟨y, hy, ψ, hψ, hyl⟩ := (hKc 0).tendsto_subseq (x := fun m => walkDraw (s (r (φ m))).2 (w (φ m)) Q 1)
    fun m => hdK _ 0 (Nat.zero_le _) ⟨1, rfl⟩
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hmem : ∀ (u : unitInterval) (z : Q.1), Tendsto (fun m => walkDraw (s (r (φ (ψ m)))).2 (w (φ (ψ m))) Q u) atTop (𝓝 z) →
      z ∈ ⋂ l, K l := fun u z hz => mem_iInter.2 fun l => (hKc l).isClosed.mem_of_tendsto hz
    ((hχ.tendsto_atTop.eventually (eventually_ge_atTop l)).mono fun m hm => hdK _ l hm ⟨u, rfl⟩)
  have hx0 := hxl.comp hψ.tendsto_atTop
  have hprot : S17.Protected (detIn s T Q O) () (r ∘ φ ∘ ψ) (fun m => w (φ (ψ m))) (⋂ l, K l) x y := by
    refine ⟨hr.comp hχ, (hKc 0).of_isClosed_subset (isClosed_iInter fun l => (hKc l).isClosed) (iInter_subset _ 0), hmem 0 x hx0, hmem 1 y hyl,
      fun m => ⟨hav _, (hdK _ 0 (Nat.zero_le _)).trans (hKO 0)⟩, hx0, hyl, fun V hV hKV => ?_⟩
    obtain ⟨l, hl⟩ := exists_subset_nhds_of_isCompact' hKd hKc (fun l => (hKc l).isClosed)
      (hV.mem_nhdsSet.2 hKV)
    exact (hχ.tendsto_atTop.eventually (eventually_ge_atTop l)).mono fun m hm => (hdK _ l hm).trans hl
  have hKV : (⋂ l, K l) ⊆ {z : Q.1 | z.1 ∈ (O : Set ℂ)} := (iInter_subset _ 0).trans (hKO 0)
  have hfin := P369.U9_intrinsic_of Unit Q.1 (fun _ => WalkCode) (detIn s T Q O) hT (detIn_ordered s T Q O) () d' hd'
    (detIn_mesh hs T Q hOc) c hc (detIn_lower h) (r ∘ φ ∘ ψ) (fun m => w (φ (ψ m))) (⋂ l, K l)
    {z | z.1 ∈ (O : Set ℂ)} x y hprot (O.isOpen.preimage continuous_subtype_val) hKV B
    (Eventually.of_forall fun m => (hcost _).le)
  have hxO : (x : ℂ) ∈ (O : Set ℂ) := hKV hprot.2.2.1
  have hyO : (y : ℂ) ∈ (O : Set ℂ) := hKV hprot.2.2.2.1
  have hdxy : P02.internalDistance d' {z | z.1 ∈ (O : Set ℂ)} x y = d (⟨x, hxO⟩, ⟨y, hyO⟩) := hd ⟨x, hxO⟩ ⟨y, hyO⟩
  rw [hdxy] at hfin
  -- the limits lie in the ports
  have hport : ∀ (i : Fin (testCode n).1.length) (z : ℕ → ST1.Sphere) (p : ℕ → ST1.Sphere) (x : Q.1),
      (∀ m, z m ∈ region (testCode n).1[i] (sl (κ m))) → (∀ m, dist (p m) (z m) ≤ sl m) →
      Tendsto (fun m => p (φ (ψ m))) atTop (𝓝 (pt (x : ℂ) : ST1.Sphere)) →
      (pt (x : ℂ) : ST1.Sphere) ∈ region (testCode n).1[i] (sl k) := fun i z p x h1 h2 h3 => by
    have h4 : Tendsto (fun m => dist (p (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun m => h2 _) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ.tendsto_atTop)
    have h5 : Tendsto (fun m => z (φ (ψ m))) atTop (𝓝 (pt (x : ℂ) : ST1.Sphere)) := (tendsto_iff_of_dist h4).1 h3
    refine region_closure (slack_succ k) (mem_closure_of_tendsto h5 (Eventually.of_forall fun m => ?_))
    exact P571.region_mono _ (slack_anti (by change k + 1 ≤ k + k₀ + _ + 1; omega)) (h1 _)
  have hp0 : (pt (x : ℂ) : ST1.Sphere) ∈ (tests n k).port ⟨0, zero_lt_one.trans hlen⟩ :=
    hport ⟨0, zero_lt_one.trans hlen⟩ z0 (fun m => walkPoint (s (r m)).2 (w m) 0) x hz0p hz0d
      (((he.continuous.tendsto x).comp hx0).congr fun m => P896.draw_spec (hav _) 0)
  have hp1 : (pt (y : ℂ) : ST1.Sphere) ∈ (tests n k).port ⟨1, hlen⟩ :=
    hport ⟨1, hlen⟩ z1 (fun m => walkPoint (s (r m)).2 (w m) 1) y hz1p hz1d
      (((he.continuous.tendsto y).comp hyl).congr fun m => P896.draw_spec (hav _) 1)
  have hle : portDistance O d n k hlen ≤ d (⟨x, hxO⟩, ⟨y, hyO⟩) :=
    iInf₂_le_of_le ⟨x, hxO⟩ hp0 (iInf₂_le_of_le ⟨y, hyO⟩ hp1 le_rfl)
  have hBge : liminf (fun m => (detIn s T Q O).cost () ((r ∘ φ ∘ ψ) m) (w (φ (ψ m)))) atTop ≤ B :=
    liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨m, hm⟩ := hb.exists
      exact hm.trans (hcost _).le
  exact absurd (((mul_le_mul_right hle (c : ℝ≥0∞)).trans hfin).trans hBge) (not_le.2 hB2)

end CriticalFK.P548
