import CriticalFK.S11DefsReadouts
import CriticalFK.P100Rem
import IGBlueprint.Lib.N37_3Uniq

/-! P229: two equal full segments, read in two charts, have corresponding raw times, and at
corresponding times the same remaining domain, if this is so at the beginning. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P229
open S05
open P106 (Gen drv dom)

/-- A chart of the closed disk in the sphere. -/
structure Emb (f : ℂ → Sph) : Prop where
  cont : Continuous f
  inj : InjOn f (Metric.closedBall 0 1)

/-- The inverse of a chart of the closed disk. -/
def back (f : ℂ → Sph) : Sph → ℂ := Function.invFunOn f (Metric.closedBall 0 1)

variable {f f' : ℂ → Sph} {d d' : MarkedD} {g g' : Geometry}

theorem Emb.back_eq (h : Emb f) {z : ℂ} (hz : ‖z‖ ≤ 1) : back f (f z) = z :=
  h.inj.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz)

theorem Emb.back_cont (h : Emb f) : ContinuousOn (back f) (f '' Metric.closedBall 0 1) := by
  let K : Set ℂ := Metric.closedBall 0 1
  have hK : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have he : IsClosedEmbedding fun z : K => f z :=
    (h.cont.comp continuous_subtype_val).isClosedEmbedding fun a b hab => Subtype.ext (h.inj a.2 b.2 hab)
  have hm : ∀ p : f '' K, back f p ∈ K ∧ f (back f p) = p := fun p =>
    ⟨Function.invFunOn_mem p.2, Function.invFunOn_eq p.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun p : f '' K => (⟨back f p, (hm p).1⟩ : K) := by
    rw [he.isEmbedding.continuous_iff]
    exact continuous_subtype_val.congr fun p => (hm p).2.symm
  exact continuous_subtype_val.comp h1

/-- Equality of the two directed curves, read on the parameters. -/
theorem ofFun_match {F G : ℝ → Sph} (hF : Continuous F) (hG : Continuous G)
    (h : Curve.ofFun F = Curve.ofFun G) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ Icc (0 : ℝ) 1, G v = F u ∧ G '' Icc 0 v = F '' Icc 0 u := by
  have key : ∀ {H : ℝ → Sph}, Continuous H → ∀ t : unitInterval,
      (Classical.epsilon fun p : RawCurve => ∀ t, p t = H t) t = H t := fun {H} hH =>
    Classical.epsilon_spec (p := fun p : RawCurve => ∀ t, p t = H t)
      ⟨⟨fun t => H t, hH.comp continuous_subtype_val⟩, fun _ => rfl⟩
  have h0 := Quot.eqvGen_exact h
  have hm := Lib.CurveBorel.matchCost_eq_zero_of_eqvGen h0
  obtain ⟨v, h1, h2, h3⟩ := Lib.N37_3Ed.exists_match2 hm ⟨u, hu⟩
  rw [key hF, key hG] at h1
  refine ⟨v, v.2, h1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', a, b⟩ := h2 ⟨r, hr.1, hr.2.trans v.2.2⟩ hr.2
    rw [key hF, key hG] at b
    exact ⟨r', ⟨r'.2.1, a⟩, b⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨r', a, b⟩ := h3 ⟨r, hr.1, hr.2.trans hu.2⟩ hr.2
    rw [key hF, key hG] at b
    exact ⟨r', ⟨r'.2.1, a⟩, b⟩

/-- The affine clock of a segment. -/
theorem affine_image {s t x : ℝ≥0} (hx : x ∈ Icc s t) : ∃ u ∈ Icc (0 : ℝ) 1,
    ((s : ℝ) + u * ((t : ℝ) - s)).toNNReal = x ∧
    (fun r : ℝ => ((s : ℝ) + r * ((t : ℝ) - s)).toNNReal) '' Icc 0 u = Icc s x := by
  have h1 : (s : ℝ) ≤ x := NNReal.coe_le_coe.2 hx.1
  have h2 : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx.2
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hst
  · obtain rfl : x = s := le_antisymm hx.2 hx.1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp, ?_⟩
    simp
  have h0 : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  refine ⟨((x : ℝ) - s) / ((t : ℝ) - s), ⟨div_nonneg (sub_nonneg.2 h1) h0.le,
    (div_le_one h0).2 (by linarith)⟩, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel, Real.toNNReal_coe]
  · ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h3 : r * ((t : ℝ) - s) ≤ x - s := (le_div_iff₀ h0).1 hr.2
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
        exact le_max_of_le_left (by nlinarith [hr.1])
      · rw [Real.toNNReal_le_iff_le_coe]; linarith
    · intro hy
      have h3 : (s : ℝ) ≤ y := NNReal.coe_le_coe.2 hy.1
      have h4 : (y : ℝ) ≤ x := NNReal.coe_le_coe.2 hy.2
      refine ⟨((y : ℝ) - s) / ((t : ℝ) - s), ⟨div_nonneg (sub_nonneg.2 h3) h0.le,
        div_le_div_of_nonneg_right (by linarith) h0.le⟩, ?_⟩
      show ((s : ℝ) + ((y : ℝ) - s) / ((t : ℝ) - s) * ((t : ℝ) - s)).toNNReal = y
      rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel, Real.toNNReal_coe]

/-- **Corresponding raw times** of two equal segments. -/
theorem raw_match {T T' : ℝ≥0 → Sph} (hT : Continuous T) (hT' : Continuous T') {s t s' t' : ℝ≥0}
    (hst' : s' ≤ t')
    (h : Curve.ofFun (fun u => T ((s : ℝ) + u * ((t : ℝ) - s)).toNNReal) =
      Curve.ofFun (fun u => T' ((s' : ℝ) + u * ((t' : ℝ) - s')).toNNReal))
    {x : ℝ≥0} (hx : x ∈ Icc s t) :
    ∃ y ∈ Icc s' t', T' y = T x ∧ T' '' Icc s' y = T '' Icc s x := by
  obtain ⟨u, hu, e1, e2⟩ := affine_image hx
  obtain ⟨v, hv, e3, e4⟩ := ofFun_match (hT.comp (by fun_prop)) (hT'.comp (by fun_prop)) h hu
  let φ : ℝ → ℝ≥0 := fun r => ((s' : ℝ) + r * ((t' : ℝ) - s')).toNNReal
  have h0 : (0 : ℝ) ≤ (t' : ℝ) - s' := sub_nonneg.2 (NNReal.coe_le_coe.2 hst')
  have hy : φ v ∈ Icc s' t' := by
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact le_max_of_le_left (by nlinarith [hv.1])
    · rw [Real.toNNReal_le_iff_le_coe]; nlinarith [hv.2]
  have e5 : φ '' Icc 0 v = Icc s' (φ v) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, Real.toNNReal_le_toNNReal (by nlinarith [hr.2])⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact le_max_of_le_left (by nlinarith [hr.1])
    · intro hyy
      obtain ⟨r, hr, a, -⟩ := affine_image (s := s') (t := t') (x := y) ⟨hyy.1, hyy.2.trans hy.2⟩
      rcases le_total r v with k | k
      · exact ⟨r, ⟨hr.1, k⟩, a⟩
      · refine ⟨v, ⟨hv.1, le_rfl⟩, le_antisymm ?_ hyy.2⟩
        rw [← a]; exact Real.toNNReal_le_toNNReal (by nlinarith)
  refine ⟨φ v, hy, ?_, ?_⟩
  · rw [← e1]; exact e3
  · rw [← e5, ← e2, image_image, image_image]; exact e4

/-! ### Remaining domains -/

theorem trace_ball (hd : P112.Marks d) (hg : Gen g) (t : ℝ≥0) : ‖parentTrace d g t‖ ≤ 1 :=
  P100.trace_le ⟨hg.tame, hg.full0⟩ hd t

theorem target_open (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : IsOpen (targetComponent d g s) := by
  refine (P103.comp_facts ((isCompact_Icc (a := 0) (b := s)).image
    (P103.parentTrace_continuous d hg.tame)) (P112.target_spec hd hg.tame s).1).1

theorem target_conn (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) :
    IsConnected (targetComponent d g s) :=
  (P103.comp_facts ((isCompact_Icc (a := 0) (b := s)).image
    (P103.parentTrace_continuous d hg.tame)) (P112.target_spec hd hg.tame s).1).2.1

/-- Near the target the disk belongs to the remaining domain. -/
theorem target_near (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) :
    ∃ ε > 0, Metric.ball d.2 ε ∩ IGBlueprint.D ⊆ targetComponent d g s := by
  have hK : IsCompact (parentTrace d g '' Icc 0 s) :=
    isCompact_Icc.image (P103.parentTrace_continuous d hg.tame)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl d.2 (by
    rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg.tame t ht)
  refine ⟨ε, hε, ?_⟩
  obtain ⟨⟨z, hz, eU⟩, δ, hδ, hc⟩ := P112.target_spec hd hg.tame s
  have hn : ‖d.2‖ = 1 := hd.2.1
  -- one common point
  obtain ⟨r, hr1, hr2⟩ := exists_between (show max (max 0 (1 - δ)) (1 - ε) < 1 by
    simp only [sup_lt_iff]; refine ⟨⟨one_pos, by linarith⟩, by linarith⟩)
  have r0 : 0 < r := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hr1)
  have hp := hc r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩
  have hpb : (r : ℂ) * d.2 ∈ Metric.ball d.2 ε ∩ IGBlueprint.D := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (r : ℂ) * d.2 - d.2 = ((r - 1 : ℝ) : ℂ) * d.2 by
        push_cast; ring, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [(le_max_right (max 0 (1 - δ)) (1 - ε)).trans_lt hr1]
    · rw [P100.mem_D, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
      exact hr2
  have hconv : IsPreconnected (Metric.ball d.2 ε ∩ IGBlueprint.D) :=
    ((convex_ball _ _).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  rw [eU] at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact hconv.subset_connectedComponentIn hpb fun w hw => ⟨hw.2, hb hw.1⟩

/-- One inclusion: corresponding traces after a common remaining domain. -/
theorem domain_sub (E : Emb f) (E' : Emb f') (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : Gen g) (hg' : Gen g') {s s' x y : ℝ≥0} (hs : s ≤ x) (hs' : s' ≤ y)
    (h0 : f '' targetComponent d g s = f' '' targetComponent d' g' s') (ht : f d.2 = f' d'.2)
    (hT : (fun u => f (parentTrace d g u)) '' Icc s x =
      (fun u => f' (parentTrace d' g' u)) '' Icc s' y) :
    f '' targetComponent d g x ⊆ f' '' targetComponent d' g' y := by
  have F : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have F' : P100.Fair g' := ⟨hg'.tame, hg'.full0⟩
  have hsub : targetComponent d g x ⊆ targetComponent d g s := by
    obtain ⟨⟨z, hz, eU⟩, -⟩ := P112.target_spec hd hg.tame x
    obtain ⟨⟨z', hz', eU'⟩, -⟩ := P112.target_spec hd hg.tame s
    obtain ⟨ε, hε, h1⟩ := target_near hd hg x
    obtain ⟨ε', hε', h2⟩ := target_near hd hg s
    obtain ⟨p, hp1, hp2⟩ : (Metric.ball d.2 (min ε ε') ∩ IGBlueprint.D).Nonempty := by
      have : d.2 ∈ closure IGBlueprint.D := by
        rw [P112.closureD, mem_closedBall_zero_iff]; exact (show ‖d.2‖ = 1 from hd.2.1).le
      exact mem_closure_iff.1 this _ Metric.isOpen_ball (Metric.mem_ball_self (lt_min hε hε'))
    have a1 := h1 ⟨Metric.ball_subset_ball (min_le_left _ _) hp1, hp2⟩
    have a2 := h2 ⟨Metric.ball_subset_ball (min_le_right _ _) hp1, hp2⟩
    rw [eU] at a1 ⊢
    rw [eU'] at a2 ⊢
    rw [connectedComponentIn_eq a1, connectedComponentIn_eq a2]
    refine connectedComponentIn_mono _ fun w hw => ⟨hw.1, fun ⟨u, hu, e⟩ => hw.2 ⟨u, ⟨hu.1, hu.2.trans hs⟩, e⟩⟩
  have hin : ∀ z ∈ targetComponent d g x, ∃ w ∈ targetComponent d' g' s', f' w = f z := fun z hz => by
    have : f z ∈ f' '' targetComponent d' g' s' := h0 ▸ mem_image_of_mem f (hsub hz)
    exact this
  have hD := P100.target_sub d g hd F
  have hD' := P100.target_sub d' g' hd' F'
  have nD : ∀ {z}, z ∈ IGBlueprint.D → ‖z‖ ≤ 1 := fun hz => (P100.mem_D.1 hz).le
  let S : Set ℂ := (fun z => back f' (f z)) '' targetComponent d g x
  have hS : ∀ p ∈ S, p ∈ targetComponent d' g' s' ∧ ∃ z ∈ targetComponent d g x, f' p = f z := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hin z hz
    have e1 : back f' (f z) = w := by rw [← e, E'.back_eq (nD (hD' s' hw))]
    exact ⟨show back f' (f z) ∈ _ from e1 ▸ hw, z, hz, show f' (back f' (f z)) = f z by rw [e1, e]⟩
  have hSc : IsPreconnected S := by
    refine (target_conn hd hg x).isPreconnected.image _ (E'.back_cont.comp E.cont.continuousOn ?_)
    intro z hz
    obtain ⟨w, hw, e⟩ := hin z hz
    exact ⟨w, mem_closedBall_zero_iff.2 (nD (hD' s' hw)), e⟩
  have hSn : S ⊆ IGBlueprint.D \ parentTrace d' g' '' Icc 0 y := by
    intro p hp
    obtain ⟨h1, z, hz, e⟩ := hS p hp
    refine ⟨hD' s' h1, ?_⟩
    rintro ⟨u, hu, rfl⟩
    rcases le_total u s' with k | k
    · obtain ⟨⟨z', hz', eU'⟩, -⟩ := P112.target_spec hd' hg'.tame s'
      rw [eU'] at h1
      exact (connectedComponentIn_subset _ _ h1).2 ⟨u, ⟨hu.1, k⟩, rfl⟩
    · have : f' (parentTrace d' g' u) ∈ (fun u => f (parentTrace d g u)) '' Icc s x := by
        rw [hT]; exact ⟨u, ⟨k, hu.2⟩, rfl⟩
      obtain ⟨v, hv, e2⟩ := this
      have e3 : parentTrace d g v = z := E.inj (mem_closedBall_zero_iff.2 (trace_ball hd hg v))
        (mem_closedBall_zero_iff.2 (nD (hD x hz))) (e2.trans e)
      obtain ⟨⟨z', hz', eU'⟩, -⟩ := P112.target_spec hd hg.tame x
      rw [eU'] at hz
      exact (connectedComponentIn_subset _ _ hz).2 ⟨v, ⟨zero_le, hv.2⟩, e3⟩
  -- a common point near the target
  obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S, p ∈ targetComponent d' g' y := by
    obtain ⟨ε, hε, h1⟩ := target_near hd hg x
    obtain ⟨ε', hε', h2⟩ := target_near hd' hg' y
    have n1 : ‖d.2‖ ≤ 1 := (show ‖d.2‖ = 1 from hd.2.1).le
    have n2 : ‖d'.2‖ ≤ 1 := (show ‖d'.2‖ = 1 from hd'.2.1).le
    have hcl : d.2 ∈ closure (Metric.ball d.2 ε ∩ IGBlueprint.D) := by
      have : d.2 ∈ closure IGBlueprint.D := by
        rw [P112.closureD, mem_closedBall_zero_iff]; exact n1
      exact Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hε, this⟩
    have hc : ContinuousWithinAt (fun z => back f' (f z)) (Metric.ball d.2 ε ∩ IGBlueprint.D) d.2 := by
      refine ((E'.back_cont _ ⟨d'.2, mem_closedBall_zero_iff.2 n2, ht.symm⟩).comp
        E.cont.continuousWithinAt ?_)
      intro z hz
      obtain ⟨w, hw, e⟩ := hin z (h1 hz)
      exact ⟨w, mem_closedBall_zero_iff.2 (nD (hD' s' hw)), e⟩
    have e0 : back f' (f d.2) = d'.2 := by rw [ht, E'.back_eq n2]
    have hne : (𝓝[Metric.ball d.2 ε ∩ IGBlueprint.D] d.2).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h3 := hc.tendsto (Metric.ball_mem_nhds (back f' (f d.2)) hε')
    have h4 : ∀ᶠ z in 𝓝[Metric.ball d.2 ε ∩ IGBlueprint.D] d.2,
        back f' (f z) ∈ Metric.ball (back f' (f d.2)) ε' ∧ z ∈ Metric.ball d.2 ε ∩ IGBlueprint.D :=
      Filter.Eventually.and h3 self_mem_nhdsWithin
    obtain ⟨z, hz1, hz2⟩ := h4.exists
    have hzS : back f' (f z) ∈ S := ⟨z, h1 hz2, rfl⟩
    refine ⟨_, hzS, h2 ⟨?_, (hSn hzS).1⟩⟩
    have : back f' (f z) ∈ Metric.ball (back f' (f d.2)) ε' := hz1
    rwa [e0] at this
  have hfin : S ⊆ targetComponent d' g' y := by
    obtain ⟨⟨z', hz', eU'⟩, -⟩ := P112.target_spec hd' hg'.tame y
    rw [eU'] at hpy ⊢
    rw [connectedComponentIn_eq hpy]
    exact hSc.subset_connectedComponentIn hp hSn
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, e⟩ := hin z hz
  refine ⟨w, hfin ⟨z, hz, ?_⟩, e⟩
  show back f' (f z) = w
  rw [← e, E'.back_eq (nD (hD' s' hw))]

/-- **Corresponding remaining domains.** -/
theorem domain_eq (E : Emb f) (E' : Emb f') (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : Gen g) (hg' : Gen g') {s s' x y : ℝ≥0} (hs : s ≤ x) (hs' : s' ≤ y)
    (h0 : f '' targetComponent d g s = f' '' targetComponent d' g' s') (ht : f d.2 = f' d'.2)
    (hT : (fun u => f (parentTrace d g u)) '' Icc s x =
      (fun u => f' (parentTrace d' g' u)) '' Icc s' y) :
    f '' targetComponent d g x = f' '' targetComponent d' g' y :=
  (domain_sub E E' hd hd' hg hg' hs hs' h0 ht hT).antisymm
    (domain_sub E' E hd' hd hg' hg hs' hs h0.symm ht.symm hT.symm)

/-! ### Strict decrease -/

theorem target_anti (hd : P112.Marks d) (hg : Gen g) {s t : ℝ≥0} (hst : s ≤ t) :
    targetComponent d g t ⊆ targetComponent d g s := by
  rw [P110.target_dom hd hg, P110.target_dom hd hg]
  refine image_mono fun z hz => ⟨hz.1, fun h => hz.2 ⟨h.1, h.2.trans ?_⟩⟩
  exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 hst)

/-- The remaining domain determines the raw time. -/
theorem target_inj (hd : P112.Marks d) (hg : Gen g) {s t : ℝ≥0}
    (h : targetComponent d g s = targetComponent d g t) : s = t := by
  rw [P110.target_dom hd hg, P110.target_dom hd hg] at h
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have h1 := (P110.mo_bij hd.1 (P101.mid_norm d.1.2 d.2) hm).injOn
  have h2 : dom g s = dom g t :=
    (h1.image_eq_image_iff sdiff_subset sdiff_subset).1 h
  have h3 : QuantumZipper.fwdHull (drv g) s = QuantumZipper.fwdHull (drv g) t := by
    have k : ∀ r : ℝ≥0, QuantumZipper.fwdHull (drv g) r = QuantumZipper.H \ dom g r := fun r =>
      (sdiff_sdiff_cancel_left (s := QuantumZipper.fwdHull (drv g) r) fun z hz => hz.1).symm
    rw [k, k, h2]
  have h4 := InteractingSLE.Sec7.Lemma71.hcapSet_eq_of_fwdHull_eq hg.drv_cont hg.drv_zero
    s.coe_nonneg h3
  have h5 := InteractingSLE.Sec7.Lemma71.hcapSet_eq_of_fwdHull_eq hg.drv_cont hg.drv_zero
    t.coe_nonneg rfl
  rw [h4] at h5
  exact NNReal.coe_injective (by linarith)

end CriticalFK.P229
