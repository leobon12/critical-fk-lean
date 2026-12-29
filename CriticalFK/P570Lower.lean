import CriticalFK.P570Visits

/-! (9.10), p.168, on the actual maps: the lower bound for one sample and the expectation. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

/-- The enlarged disk of a code is in U and avoids the anchors. -/
def Clear (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (c : S15.GridCode) : Prop :=
  (∀ z : prototypeChart.1, z.1 ∈ S15.enlargedDisk shellGeometry (actualShell c) → z ∈ (visitWitness x ξ D η₀).U) ∧
    (visitWitness x ξ D η₀).p₀.1 ∉ S15.enlargedDisk shellGeometry (actualShell c) ∧
    (visitWitness x ξ D η₀).p₁.1 ∉ S15.enlargedDisk shellGeometry (actualShell c)

theorem clear_ae (k : Known x ξ D η₀) (N : ℕ) : ∀ᵐ ω ∂ordinaryProposalLaw x,
    ω ∈ (visitFamily x ξ D η₀).event → ω ∈ (visitErrors x ξ D η₀).2 N → ∀ c ∈ (modification x ξ D).2.codes N,
      ω ∈ goodShell x (modification x ξ D).1 (modification x ξ D).2 c → ω ∈ visitedHole x ξ D η₀ c →
      Clear x ξ D η₀ c := by
  have h : ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ (c : S15.GridCode) (a : ℕ), ω ∈ visitHit x ξ D η₀ c a →
      ω ∈ measurableCore (ordinaryProposalLaw x) (visitHit x ξ D η₀ c a) :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun a => (P569.core_ae (k.hit_null c a)).mem_iff.mono fun _ h => h.2
  have h2 : ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ e ∈ (visitFamily x ξ D η₀).entries N,
      ω ∈ (visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e → Clear x ξ D η₀ (entryOf e).1 := by
    refine (ae_ball_iff (Finset.countable_toSet _)).2 fun e he => ?_
    have hm : MeasurableSet ((visitFamily x ξ D η₀).event ∩ (visitFamily x ξ D η₀).hit N e) := by
      rw [event_eq, hit_eq]
      exact (measurableCore_measurable _ _).inter ((measurableCore_measurable _ _).inter (k.errors.1 N).2)
    exact ((ae_restrict_iff' hm).1 (k.errors.2.2.2.2.1 N e he)).mono fun ω h hω => (h hω).1
  filter_upwards [h, h2] with ω h h2 hE hG c hc hg hv
  have he : Encodable.encode ((c, (visitRecipe x ξ D η₀ c ω : ℕ)) : VisitEntry) ∈
      (visitFamily x ξ D η₀).entries N := by
    rw [entries_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hc, Finset.mem_range.2 (Fin.is_lt _)⟩)
  have := h2 _ he ⟨hE, by rw [hit_eq, entryOf_encode]; exact ⟨h c _ ⟨⟨hg, hv⟩, rfl⟩, hG⟩⟩
  rwa [entryOf_encode] at this

/-- The two ends of the fixed window of times, between L/4 and 3L/4 on the event. -/
abbrev window (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) : Set ℝ :=
  Icc ((visitWitness x ξ D η₀).A / 2) (3 * (visitWitness x ξ D η₀).A / 4)

/-- The selected path in the sample ω. -/
abbrev path (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (ω : OrdinaryProposalSample Ω) :
    C(ℝ, prototypeChart.1) :=
  ordinaryGeodesic x ξ D (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 ω.1.1

theorem window_sub (hs : (visitWitness x ξ D η₀).Safe) {ω : OrdinaryProposalSample Ω}
    (hE : ω ∈ visitEvent x ξ D η₀) : window x ξ D η₀ ⊆
      Icc (((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal / 4)
        (3 * ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal / 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hA, hA1, hA2, -⟩ := hs
  obtain ⟨h1, h2, -⟩ := hE.1
  have hfin := h2.ne_top
  have h1' := (ENNReal.ofReal_lt_iff_lt_toReal hA.le hfin).1 h1
  have h2' := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 h2
  exact Icc_subset_Icc (by linarith) (by linarith)

/-- The bound for one sample: covering, a short time near the marks, and a short time in each hole. -/
theorem weight_lower (k : Known x ξ D η₀) (N : ℕ) {r : ℝ} : ∀ᵐ ω ∂ordinaryProposalLaw x,
    ω ∈ (visitFamily x ξ D η₀).event → ω ∈ (visitErrors x ξ D η₀).2 N →
    (∀ z ∈ coverSet x ξ D η₀ r, (modification x ξ D).2.density * N ≤ ((((modification x ξ D).2.codes N).filter
      (fun c => ω ∈ goodShell x (modification x ξ D).1 (modification x ξ D).2 c ∧
        z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)) →
    volume {t | t ∈ window x ξ D η₀ ∧ (path x ξ D η₀ ω t).1 ∈ Metric.ball 0 r ∪ Metric.ball 1 r} ≤
      ENNReal.ofReal ((visitWitness x ξ D η₀).A / 8) →
    ENNReal.ofReal ((modification x ξ D).2.density / (8 * (modification x ξ D).1.diameter) *
      (visitWitness x ξ D η₀).A * N) ≤ (visitFamily x ξ D η₀).inputWeight N ω := by
  obtain ⟨⟨-, -, -, -, hK₀, -⟩, -, -, hsys, hdia, -, -⟩ := k.valid
  obtain ⟨hβ, -, hcodes, -⟩ := k.covers
  have hdia' := ae_all_iff.2 fun c => (ae_restrict_iff' (hsys c).1).1 (hdia c)
  filter_upwards [visited_weight_le k N, clear_ae k N, k.geod, hdia'] with ω hw hcl hgeo hdiam hE hG hcov hnear
  have hE' : ω ∈ visitEvent x ξ D η₀ := by
    rw [event_eq] at hE; exact measurableCore_subset _ _ hE
  obtain ⟨hγ, hγK⟩ := hgeo hE'
  have hA := k.safe.2.2.2.2.2.2.2.2.2.1
  have hWU := (subset_closure (s := (visitWitness x ξ D η₀).U)).trans k.safe.2.2.2.1
  have hwin := window_sub k.safe hE'
  set γ := path x ξ D η₀ ω with hγdef
  have hcont : Continuous fun t => (γ t).1 := by fun_prop
  let G := ((modification x ξ D).2.codes N).filter
    (fun c => ω ∈ goodShell x (modification x ξ D).1 (modification x ξ D).2 c)
  let T : S15.GridCode → Set ℝ := fun c => {t | (γ t).1 ∈ S15.shellHole shellGeometry (actualShell c)}
  let P : Set ℝ := {t | t ∈ window x ξ D η₀ ∧ (γ t).1 ∉ Metric.ball 0 r ∪ Metric.ball 1 r}
  have hTm : ∀ c, MeasurableSet (T c) := fun c => (Metric.isOpen_ball.preimage hcont).measurableSet
  have hPm : MeasurableSet P := measurableSet_Icc.inter
    ((Metric.isOpen_ball.union Metric.isOpen_ball).preimage hcont).measurableSet.compl
  have hcount := count_time G T hTm hPm (k := (modification x ξ D).2.density * N) fun t ht => by
    have := hcov (γ t).1 ⟨⟨γ t, hγK (mem_range_self t), rfl⟩, ht.2⟩
    rw [Finset.filter_filter]; exact this
  have hP : ENNReal.ofReal ((visitWitness x ξ D η₀).A / 8) ≤ volume P := by
    have h1 : volume (window x ξ D η₀) ≤ volume P + ENNReal.ofReal ((visitWitness x ξ D η₀).A / 8) := by
      refine (measure_mono fun t ht => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl hnear))
      by_cases h : (γ t).1 ∈ Metric.ball 0 r ∪ Metric.ball 1 r
      exacts [.inr ⟨ht, h⟩, .inl ⟨ht, h⟩]
    rw [Real.volume_Icc, show 3 * (visitWitness x ξ D η₀).A / 4 - (visitWitness x ξ D η₀).A / 2 =
      (visitWitness x ξ D η₀).A / 8 + (visitWitness x ξ D η₀).A / 8 by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hsum : ∑ c ∈ G, volume (T c ∩ P) ≤ ENNReal.ofReal (modification x ξ D).1.diameter *
      (visitFamily x ξ D η₀).inputWeight N ω := by
    refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal (modification x ξ D).1.diameter)) (hw hE hG))
    rw [Finset.mul_sum, ← Finset.filter_filter,
      Finset.sum_filter (p := fun c => ω ∈ visitedHole x ξ D η₀ c)]
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨hcN, hcg⟩ := Finset.mem_filter.1 hc
    split_ifs with hvis
    · have hclear := hcl hE hG c hcN hcg hvis
      have hr0 := (hcodes N c hcN).2.2.1
      have hw0 : 0 < S18.weight ξ.val (actualShell c).label := Real.rpow_pos_of_pos two_pos _
      rw [← ENNReal.ofReal_mul hK₀.le]
      refine (measure_mono fun t ht => ?_).trans (hole_time hγ (z := (actualShell c).center)
        (a := (shellGeometry.inner - shellGeometry.clearance) * (actualShell c).radius)
        (b := 2 * (actualShell c).radius) ?_ ?_ ?_ (V := {z | shellGeometry.inner * (actualShell c).radius <
          dist z.1 (actualShell c).center ∧ dist z.1 (actualShell c).center <
            shellGeometry.enlargement * (actualShell c).radius}) (fun z hz => hWU (hclear.1 z hz.2))
        (mul_pos hK₀ hw0).le (fun p q hp hq => hdiam c hcg.1 p q hp hq))
      · have h1 := hwin ht.2.1
        exact ⟨⟨(div_nonneg ENNReal.toReal_nonneg (by norm_num)).trans h1.1, h1.2.trans (by
          have : (0:ℝ) ≤ ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal := ENNReal.toReal_nonneg
          linarith)⟩, ht.1⟩
      · simp only [shellGeometry]; nlinarith
      · have := not_lt.1 fun h => hclear.2.1 (Metric.mem_ball.2 h)
        refine le_trans ?_ this
        simp only [shellGeometry]; nlinarith
      · have := not_lt.1 fun h => hclear.2.2 (Metric.mem_ball.2 h)
        refine le_trans ?_ this
        simp only [shellGeometry]; nlinarith
    · refine (measure_mono_null (t := ∅) (fun t ht => ?_) measure_empty).le
      exact hvis ⟨t, hwin ht.2.1, ht.1⟩
  have hK' : ENNReal.ofReal (modification x ξ D).1.diameter ≠ 0 := (ENNReal.ofReal_pos.2 hK₀).ne'
  refine (ENNReal.mul_le_mul_iff_right hK' ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_)
    (((mul_le_mul' (le_refl (ENNReal.ofReal ((modification x ξ D).2.density * N))) hP).trans hcount).trans hsum))
  rw [← ENNReal.ofReal_mul hK₀.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end CriticalFK.P570
