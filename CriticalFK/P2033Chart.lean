import CriticalFK.P1818

/-! P2033, part 1: one Borel function reads the length of a loop inside ANY window from the field in the window (`P1818` has it for the prototype ring, at all scales).
The chart of the inside of the loop maps an annulus near the circle into the window; "into the window" is said on countably many points by the distance to the complement. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2033
open InteractingSLE.WangWu
open CriticalFK.P1818 (An an_open an_ball edgeWin edge_le edge_flat cayley_lt cayley_an rm total measurable_total Cuts)

/-- Points of the window with distance at least 1/(k+1) from the complement. -/
def Deep (U : Window) (k : ℕ) : Set ℂ := {w | ((k : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist w (U : Set ℂ)ᶜ}

theorem deep_closed (U : Window) (k : ℕ) : IsClosed (Deep U k) := isClosed_le continuous_const Metric.continuous_infEDist

theorem deep_sub (U : Window) (k : ℕ) : Deep U k ⊆ (U : Set ℂ) := fun w hw => by
  by_contra h
  have h1 : Metric.infEDist w (U : Set ℂ)ᶜ = 0 := Metric.infEDist_zero_of_mem h
  have h2 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist w (U : Set ℂ)ᶜ := hw
  rw [h1] at h2
  exact ENNReal.inv_ne_zero.2 (by finiteness) (le_antisymm h2 bot_le)

theorem compact_deep {U : Window} {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ (U : Set ℂ)) : ∃ k, K ⊆ Deep U k := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0, empty_subset _⟩
  obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn hn (Metric.continuous_infEDist (s := (U : Set ℂ)ᶜ)).continuousOn
  have h0 : Metric.infEDist w (U : Set ℂ)ᶜ ≠ 0 := fun h0 => by
    have := (Metric.mem_iff_infEDist_zero_of_closed (x := w) (U.isOpen.isClosed_compl)).2
    rcases ((U : Set ℂ)ᶜ).eq_empty_or_nonempty with he | hne
    · rw [he, Metric.infEDist_empty] at h0; exact ENNReal.top_ne_zero h0
    · exact this h0 (h hw)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt h0
  refine ⟨k, fun v hv => ?_⟩
  change ((k : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist v (U : Set ℂ)ᶜ
  refine le_trans (ENNReal.inv_le_inv.2 le_self_add) (hk.le.trans (hm hv))

/-- The base point number n lies inside, and the chart maps the annulus into the window. -/
def Ok (U : Window) (n m k : ℕ) (l : ST3.Loop) : Prop :=
  TopologicalSpace.denseSeq ℂ n ∈ jordanIn (P39.planeTrace l) ∧
  S05M2.Disky (P39.complementWindow l) (TopologicalSpace.denseSeq ℂ n) ∧
  ∀ j, TopologicalSpace.denseSeq ℂ j ∈ An m → rm n l (TopologicalSpace.denseSeq ℂ j) ∈ Deep U k

theorem measurableSet_ok (U : Window) (n m k : ℕ) : MeasurableSet {l | Ok U n m k l} := by
  refine ((measurable_id.prodMk measurable_const) P39.plane_inside_membership_measurable).inter
    (((measurable_id.prodMk measurable_const) P39.riemann_locus_measurable).inter ?_)
  refine P484.measurableSet_all fun j => ?_
  by_cases hj : TopologicalSpace.denseSeq ℂ j ∈ An m
  · simp only [hj, true_imp_iff]
    exact (P484.measurable_rmapAt _ _) (deep_closed U k).measurableSet
  · simp [hj]

theorem ok_maps {U : Window} {n m k : ℕ} {l : ST3.Loop} (h : Ok U n m k l) : MapsTo (rm n l) (An m) (points U) := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨hb, -, -⟩ := S05M2.rmap_isNorm h2
  have hd : DifferentiableOn ℂ (rm n l) (An m) := hb.1.mono an_ball
  intro z hz
  refine deep_sub U k ?_
  have h4 : z ∈ closure (An m ∩ range (TopologicalSpace.denseSeq ℂ)) :=
    (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter (an_open m) hz
  have h5 : ContinuousWithinAt (rm n l) (An m ∩ range (TopologicalSpace.denseSeq ℂ)) z := (hd.continuousOn z hz).mono inter_subset_left
  refine closure_minimal ?_ (deep_closed U k) (h5.mem_closure_image h4)
  rintro _ ⟨w, ⟨hw, j, rfl⟩, rfl⟩
  exact h3 j hw

/-- Near its boundary the inside of a loop of the window lies in the window. -/
theorem exists_ok {U : Window} {l : ST3.Loop} (hs : l.IsSimple) (ht : l.trace ⊆ onSphere U) : ∃ n m k, Ok U n m k l := by
  have hi : (OnePoint.infty : ST3.Sphere) ∉ l.trace := fun h => by
    obtain ⟨z, -, hz⟩ := ht h; exact OnePoint.coe_ne_infty z hz
  have hJ := P39.planeTrace_jordan hs hi
  have hne : (jordanIn (P39.planeTrace l)).Nonempty := by
    obtain ⟨h, -, h2⟩ := exists_homeomorph_jordanIn hJ
    exact h2 ▸ ⟨h 0, 0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨_, hz, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (isOpen_jordanIn hJ) hne
  obtain ⟨h1, -, -⟩ := P39.interiorMap_spec hJ hz
  change SupercriticalConformalCovariance.IsConformalBijection (rm n l) _ _ at h1
  have hsub : P39.planeTrace l ⊆ points U := fun w hw => by
    obtain ⟨u, hu, e⟩ := ht hw
    rwa [← OnePoint.coe_injective e]
  have hcl : closure (jordanIn (P39.planeTrace l)) = jordanIn (P39.planeTrace l) ∪ P39.planeTrace l := closure_jordanIn hJ
  have hTc : IsCompact (P39.planeTrace l) := by
    have hc : IsClosed (P39.planeTrace l) := (P170.trace_isClosed l).preimage OnePoint.continuous_coe
    exact (isBounded_jordanIn hJ).isCompact_closure.of_isClosed_subset hc (hcl ▸ subset_union_right)
  -- a compact neighbourhood of the trace in the window
  obtain ⟨L, hL, hL1, hL2⟩ := exists_compact_between hTc U.isOpen hsub
  obtain ⟨k, hk⟩ := compact_deep hL hL2
  let C : Set ℂ := closure (jordanIn (P39.planeTrace l)) \ interior L
  have hC : IsCompact C := (isBounded_jordanIn hJ).isCompact_closure.diff isOpen_interior
  have hCi : C ⊆ jordanIn (P39.planeTrace l) := fun w hw => by
    have := hw.1
    rw [hcl] at this
    exact this.resolve_right fun h => hw.2 (hL1 h)
  let ι := Function.invFunOn (rm n l) (Metric.ball 0 1)
  have hι : ContinuousOn ι (jordanIn (P39.planeTrace l)) := by
    rw [← h1.2.image_eq]
    exact (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball h1.1 h1.2.injOn).continuousOn
  have hK : IsCompact (ι '' C) := hC.image_of_continuousOn (hι.mono hCi)
  have hKb : ∀ w ∈ ι '' C, ‖w‖ < 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : w ∈ rm n l '' Metric.ball 0 1 := h1.2.image_eq.symm ▸ hCi hw
    exact mem_ball_zero_iff.1 (Function.invFunOn_mem h2)
  obtain ⟨ρ, hρ, hKρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ w ∈ ι '' C, ‖w‖ ≤ ρ := by
    rcases (ι '' C).eq_empty_or_nonempty with he | hn
    · exact ⟨0, one_pos, fun w hw => by rw [he] at hw; exact hw.elim⟩
    · obtain ⟨w, hw, hm⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
      exact ⟨‖w‖, hKb w hw, fun v hv => hm hv⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hρ)
  refine ⟨n, m, k, hz, P39.jordan_disky hJ hz, fun j hj => hk (interior_subset ?_)⟩
  set q := TopologicalSpace.denseSeq ℂ j
  have hq := an_ball hj
  by_contra hc
  have h4 : rm n l q ∈ C := ⟨subset_closure (h1.2.mapsTo hq), hc⟩
  have h5 : ι (rm n l q) = q := h1.2.injOn (Function.invFunOn_mem ⟨q, hq, rfl⟩) hq (Function.invFunOn_eq ⟨q, hq, rfl⟩)
  have h6 := hKρ _ ⟨_, h4, h5⟩
  have h7 := hj.1
  have h8 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-! ## The reader -/

def chart (U : Window) (c : ℂ) (δ : ℝ) (n m k : ℕ) (l : ST3.Loop) : ℂ → ℂ :=
  if Ok U n m k l then fun z => rm n l (S04.cayley z) else fun z => c + (δ : ℂ) * S04.cayley z

theorem chart_conf {U : Window} {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hU : Metric.ball c δ ⊆ (U : Set ℂ)) (n m k : ℕ) (l : ST3.Loop) :
    Conf (chart U c δ n m k l) (edgeWin m) U := by
  have cc : Conf S04.cayley (edgeWin m) dWin :=
    ⟨P189.conf_cayley.diff.mono (edge_le m), P189.conf_cayley.inj.mono (edge_le m), fun z hz => P189.conf_cayley.maps hz.1⟩
  unfold chart
  split_ifs with h
  · obtain ⟨hb, -, -⟩ := S05M2.rmap_isNorm h.2.1
    exact ⟨(hb.1.mono an_ball).comp cc.diff fun z hz => cayley_an hz,
      (hb.2.injOn.mono an_ball).comp cc.inj fun z hz => cayley_an hz, fun z hz => ok_maps h (cayley_an hz)⟩
  · have h0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    refine ⟨(cc.diff.const_mul _).const_add _, fun z hz w hw e => cc.inj hz hw (mul_left_cancel₀ h0 (add_left_cancel e)), fun z hz => hU ?_⟩
    have h1 := cayley_lt hz.1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    nlinarith

def readAt (U : Window) (c : ℂ) (δ : ℝ) (i : ℕ × ℕ × ℕ) (p : Fld U × ST3.Loop) : ℝ≥0∞ :=
  total (edgeWin i.2.1) (chg 2 (edgeWin i.2.1) (chart U c δ i.1 i.2.1 i.2.2 p.2) p.1)

theorem measurable_readAt {U : Window} {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hU : Metric.ball c δ ⊆ (U : Set ℂ)) (i : ℕ × ℕ × ℕ) :
    Measurable (readAt U c δ i) := by
  obtain ⟨n, m, k⟩ := i
  have h1 := S05M6.measurable_chg_family (Ω := ST3.Loop) 2 (U := U) (V := edgeWin m) (F := chart U c δ n m k)
    (chart_conf hδ hU n m k) fun z _ => by
      have e : (fun l => chart U c δ n m k l z) = fun l => if Ok U n m k l then rm n l (S04.cayley z) else c + (δ : ℂ) * S04.cayley z := by
        funext l; unfold chart; split_ifs <;> rfl
      rw [e]
      exact Measurable.ite (measurableSet_ok U n m k) (P484.measurable_rmapAt _ _) measurable_const
  exact (measurable_total (edge_flat m)).comp h1

/-- **The value** at a loop along which the sphere cuts, for every good chart. -/
theorem value_at {U : Window} {c : ℂ} {δ : ℝ} {s : ST2.State} {l : ST3.Loop} (hc : Cuts (s,l)) (hs : l.IsSimple) (h : ℝ) (ht : l.trace ⊆ onSphere U)
    {n m k : ℕ} (hok : Ok U n m k l) : ENNReal.ofReal (S04.boundaryScale 2) *
      readAt U c δ (n,m,k) (restrictField U (shift (ST2.localField 2 s.1) h),l) = ENNReal.ofReal (Real.exp h * S09.intrinsicLength s l) := by
  have hli : (OnePoint.infty : ST3.Sphere) ∉ l.trace := fun h => by
    obtain ⟨w, -, hw⟩ := ht h; exact OnePoint.coe_ne_infty w hw
  have hJ := P39.planeTrace_jordan hs hli
  obtain ⟨h1, -, -⟩ := P39.interiorMap_spec hJ hok.1
  change SupercriticalConformalCovariance.IsConformalBijection (rm n l) _ _ at h1
  let ρ : ℂ → ℂ := fun w => rm n l (S04.cayley w)
  have hb : ∀ w ∈ points hWin, S04.cayley w ∈ Metric.ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (cayley_lt hw)
  have cρ : Conf ρ hWin ⊤ :=
    ⟨h1.1.comp P189.conf_cayley.diff hb, h1.2.injOn.comp P189.conf_cayley.inj hb, fun _ _ => trivial⟩
  have hρ : (fun w => pt (ρ w)) '' points hWin = S08.sideDomain l false := by
    rw [show S08.sideDomain l false = ST3.loopInterior l from rfl, ← P39.inside_eq_loopInterior hs hli, ← h1.2.image_eq, image_image]
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hb w hw, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ points dWin := by rwa [P189.points_disk]
      refine ⟨S04.uncayley v, P189.conf_uncayley.maps hv', ?_⟩
      change pt (rm n l (S04.cayley (S04.uncayley v))) = pt (rm n l v)
      rw [P189.cayley_uncayley hv']
  have key := (hc.value cρ hρ (edge_le m) (edge_flat m) h).2
  have cE : Conf (fun z => rm n l (S04.cayley z)) (edgeWin m) U := by
    obtain ⟨hb', -, -⟩ := S05M2.rmap_isNorm hok.2.1
    exact ⟨cρ.diff.mono (edge_le m), cρ.inj.mono (edge_le m), fun z hz => ok_maps hok (cayley_an hz)⟩
  have e1 : chg 2 (edgeWin m) (chart U c δ n m k l) (restrictField U (shift (ST2.localField 2 s.1) h)) =
      chg 2 (edgeWin m) ρ (shift (ST2.localField 2 s.1) h) := by
    rw [chart, ite_eq_left hok, P189.chg_rest (le_top : U ≤ ⊤) cE]
  unfold readAt
  dsimp only
  rw [e1, key]

/-- **One Borel function reads the length of a loop inside the window U from the field in U**, for almost every sphere at all heights. -/
theorem exists_reader (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (U : Window) :
    ∃ Λ : Fld U × ST3.Loop → ℝ, Measurable Λ ∧ ∀ ℓ, P1758.IsLength ℓ → ∀ᵐ T ∂P701.sphereLoops, ∀ (h : ℝ) (i : ST3.Occurrence T.2),
      (ST3.occurrenceLoop i).trace ⊆ onSphere U →
        Λ (restrictField U (shift (ST2.localField 2 T.1.1) h),ST3.occurrenceLoop i) = Real.exp h * ℓ (T.1,ST3.occurrenceLoop i) := by
  rcases (U : Set ℂ).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
  · refine ⟨fun _ => 0, measurable_const, fun ℓ _ => ae_of_all _ fun T h i ht => ?_⟩
    obtain ⟨q, hq⟩ : (ST3.occurrenceLoop i).trace.Nonempty := range_nonempty _
    obtain ⟨z, hz, -⟩ := ht hq
    have hz : z ∈ (U : Set ℂ) := hz
    rw [h0] at hz; exact hz.elim
  obtain ⟨δ, hδ, hU⟩ := Metric.isOpen_iff.1 U.isOpen c hc
  let e : ℕ ≃ ℕ × ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm
  have hex : ∀ p : Fld U × ST3.Loop, ∃ i : ℕ, Ok U (e i).1 (e i).2.1 (e i).2.2 p.2 ∨ ∀ j : ℕ, ¬ Ok U (e j).1 (e j).2.1 (e j).2.2 p.2 := fun p => by
    by_cases h : ∃ i : ℕ, Ok U (e i).1 (e i).2.1 (e i).2.2 p.2
    · exact h.imp fun i hi => .inl hi
    · exact ⟨0, .inr (not_exists.1 h)⟩
  have hm : Measurable fun p => readAt U c δ (e (Nat.find (hex p))) p :=
    Measurable.find (fun i : ℕ => measurable_readAt hδ hU (e i)) (fun i => by
      have h2 : MeasurableSet {l | ∀ j : ℕ, ¬ Ok U (e j).1 (e j).2.1 (e j).2.2 l} :=
        P484.measurableSet_all fun j => (measurableSet_ok _ _ _ _).compl
      exact measurable_snd ((measurableSet_ok U (e i).1 (e i).2.1 (e i).2.2).union h2)) hex
  refine ⟨fun p => (ENNReal.ofReal (S04.boundaryScale 2) * readAt U c δ (e (Nat.find (hex p))) p).toReal,
    (hm.const_mul _).ennreal_toReal, fun ℓ hℓ => ?_⟩
  have hsim : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1
  filter_upwards [hℓ.eq, hsim, P1818.all_cuts h9] with T h1 h2 h3 h i ht
  have hs := h2.1 i
  rw [h1 i]
  have hpos : 0 < S09.intrinsicLength T.1 (ST3.occurrenceLoop i) := by
    obtain ⟨b, p, e, a1, a2, -⟩ := h3 i
    rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ a1 a2]; exact a1.1
  set q : Fld U × ST3.Loop := (restrictField U (shift (ST2.localField 2 T.1.1) h),ST3.occurrenceLoop i)
  have hok := (Nat.find_spec (hex q)).resolve_right fun hn => by
    obtain ⟨n, m, k, h4⟩ := exists_ok hs ht
    refine hn (e.symm (n,m,k)) ?_
    rw [e.apply_symm_apply]; exact h4
  change (ENNReal.ofReal (S04.boundaryScale 2) * readAt U c δ (e (Nat.find (hex q))) q).toReal = _
  rw [value_at (h3 i) hs h ht hok, ENNReal.toReal_ofReal (by positivity)]

end CriticalFK.P2033
#print axioms CriticalFK.P2033.exists_reader
