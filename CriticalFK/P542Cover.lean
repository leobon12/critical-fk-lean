import CriticalFK.P542Geom
import CriticalFK.P516Codes
import CriticalFK.I01StatementsChartReadouts

/-! P542: Corollary 8.4 from the density budgets, and its first part from its second part (p. 148). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- The curves with a fixed spherical advance, for one comparison chart f. -/
def advFam (f : ST1.Sphere ≃ₜ ST1.Sphere) (δ : ℝ) : Set (Curve ST1.Sphere) :=
  advanceFamily f.symm δ

/-- A connected set of diameter ≥ δ is not covered by finitely many pairwise separated sets of
diameter < δ. Here for the range of a curve. -/
theorem exists_outside {δ : ℝ} (hδ : 0 < δ) (P : Finset ST1.Sphere) : ∃ η > 0, (∀ (q : Curve ST1.Sphere) (s t : Time), δ ≤ dist (q s) (q t) →
      ∃ u, ∀ p ∈ P, η ≤ dist (q u) p) := by
  classical
  -- radii: smaller than δ/4 and than a quarter of the mutual distances
  obtain ⟨η, hη, h1, h2⟩ : ∃ η > 0, 2 * η < δ ∧ ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 2 * η < dist p p' := by
    have h3 : ∀ x ∈ P.offDiag, (0 : ℝ) < dist x.1 x.2 := fun x hx =>
      dist_pos.2 (Finset.mem_offDiag.1 hx).2.2
    obtain ⟨m, hm, hm'⟩ := P516.finite_positive_lower P.offDiag (fun x => dist x.1 x.2) h3
    refine ⟨min (δ / 3) (m / 3), by positivity, ?_, fun p hp p' hp' hne => ?_⟩
    · have := min_le_left (δ / 3) (m / 3); linarith
    · have h4 := hm' (p, p') (Finset.mem_offDiag.2 ⟨hp, hp', hne⟩)
      have := min_le_right (δ / 3) (m / 3)
      simp only at h4; linarith
  refine ⟨η, hη, fun q s t hst => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hps⟩ := hcon s
  -- the set of times with q near p is clopen
  have hopen : IsOpen {u | dist (q u) p < η} := isOpen_lt (q.continuous.dist continuous_const) continuous_const
  have hclosed : IsClosed {u | dist (q u) p < η} := by
    rw [← isOpen_compl_iff]
    have : {u | dist (q u) p < η}ᶜ = ⋃ p' ∈ P.erase p, {u | dist (q u) p' < η} := by
      ext u
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_erase, exists_prop]
      constructor
      · intro hu
        obtain ⟨p', hp', h5⟩ := hcon u
        exact ⟨p', ⟨fun h => hu (h ▸ h5), hp'⟩, h5⟩
      · rintro ⟨p', ⟨hne, hp'⟩, h5⟩ h6
        have := h2 p' hp' p hp hne
        have h7 := dist_triangle_left p' p (q u)
        linarith
    rw [this]
    exact isOpen_biUnion fun p' _ => isOpen_lt (q.continuous.dist continuous_const) continuous_const
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s, hps⟩
  have ht : t ∈ {u | dist (q u) p < η} := huniv ▸ mem_univ t
  have := dist_triangle_right (q s) (q t) p
  change dist (q t) p < η at ht
  linarith

/-- Distance to z in the plane, cut off at m; it is continuous on the sphere. -/
def capDist (z : ℂ) (m : ℝ) : ST1.Sphere → ℝ := fun x => OnePoint.elim x m (fun w => min (dist w z) m)

theorem capDist_continuous (z : ℂ) (m : ℝ) : Continuous (capDist z m) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, (continuous_id.dist continuous_const).min continuous_const⟩
  have h : ∀ᶠ w : ℂ in coclosedCompact ℂ, capDist z m (w : OnePoint ℂ) = m := by
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [(isCompact_closedBall z m).compl_mem_cocompact] with w hw
    change min (dist w z) m = m
    rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hw
    exact min_eq_right hw.le
  exact Tendsto.congr' (h.mono fun _ e => e.symm) tendsto_const_nhds

/-- A curve on the sphere which is close to z at one time and far from z at another contains a crossing. -/
theorem crossing_sub (β : Curve ST1.Sphere) (a b : Time) {z : ℂ} {s u v : ℝ} (hs : 0 < s) (huv : u < v)
    (ha : β a ∈ pt '' Metric.ball z (u * s)) (hb : β b ∉ pt '' Metric.closedBall z (v * s)) :
    ∃ g : C(Time, Time), (Monotone g ∨ Antitone g) ∧ ∃ p : Curve ℂ,
      p ∈ (RoundRing.mk z s u v).through ∧ ∀ t, β (g t) = pt (p t) := by
  wlog hab : a ≤ b generalizing β a b
  · let σ : C(Time, Time) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    have hσ : ∀ t, σ (σ t) = t := unitInterval.symm_symm
    have hanti : Antitone σ := fun x y h => by
      change (1 : ℝ) - y ≤ 1 - x; have : (x : ℝ) ≤ y := h; linarith
    obtain ⟨g, hg, p, hp, h⟩ := this (β.comp σ) (σ a) (σ b) (by simpa [hσ] using ha) (by simpa [hσ] using hb)
      (hanti (le_of_not_ge hab))
    exact ⟨σ.comp g, hg.symm.imp (fun h => hanti.comp h) (fun h => hanti.comp_monotone h), p, hp, h⟩
  have hmul : u * s < v * s := mul_lt_mul_of_pos_right huv hs
  let G : C(Time, ℝ) := ⟨fun t => capDist z (v * s + s) (β t), (capDist_continuous _ _).comp β.continuous⟩
  have hGa : G a < u * s := by
    obtain ⟨w, hw, he⟩ := ha
    change capDist z (v * s + s) (β a) < _
    rw [← he]; exact (min_le_left _ _).trans_lt hw
  have hGb : v * s < G b := by
    change _ < capDist z (v * s + s) (β b)
    induction h : β b using OnePoint.rec with
    | infty => change v * s < v * s + s; linarith
    | coe w =>
      refine lt_min ?_ (by linarith)
      by_contra hw
      exact hb ⟨w, not_lt.1 hw, h.symm⟩
  obtain ⟨t₁, t₂, -, hlt, -, h1, h2, h3⟩ := P516.crossing_times G hab hGa hmul hGb
  let g := P516.subclock t₁ t₂ hlt.le
  have hG : ∀ t, G (g t) ≤ v * s := by
    intro t
    by_cases ht0 : (t : ℝ) = 0
    · have ht : t = ⟨0, by norm_num⟩ := Subtype.ext ht0
      rw [ht, P516.subclock_zero, h1]; exact hmul.le
    by_cases ht1 : (t : ℝ) = 1
    · have ht : t = ⟨1, by norm_num⟩ := Subtype.ext ht1
      rw [ht, P516.subclock_one, h2]
    have := P516.subclock_interior t₁ t₂ t hlt (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) (lt_of_le_of_ne t.2.2 ht1)
    exact (h3 _ this.1 this.2).2.le
  have hfin : ∀ t, ∃ w : ℂ, β (g t) = pt w ∧ G (g t) = dist w z := by
    intro t
    have h4 := hG t
    change capDist z (v * s + s) (β (g t)) ≤ _ at h4
    change ∃ w : ℂ, β (g t) = pt w ∧ capDist z (v * s + s) (β (g t)) = _
    induction h : β (g t) using OnePoint.rec with
    | infty => rw [h] at h4; change v * s + s ≤ v * s at h4; linarith
    | coe w =>
      rw [h] at h4
      refine ⟨w, rfl, ?_⟩
      change min (dist w z) (v * s + s) ≤ _ at h4
      change min (dist w z) (v * s + s) = _
      rcases min_le_iff.1 h4 with h5 | h5
      · exact min_eq_left (by linarith)
      · linarith
  choose p hp hpG using hfin
  have hpc : Continuous p := by
    rw [P30.isOpenEmbedding_pt.isInducing.continuous_iff]
    exact (β.continuous.comp g.continuous).congr hp
  refine ⟨g, Or.inl (P516.subclock_mono _ _ _), ⟨p, hpc⟩, ⟨?_, ?_, fun t h0 h1' => ?_⟩, hp⟩
  · change dist (p _) z = u * s
    rw [← hpG, P516.subclock_zero, h1]
  · change dist (p _) z = v * s
    rw [← hpG, P516.subclock_one, h2]
  · change u * s < dist (p t) z ∧ dist (p t) z < v * s
    rw [← hpG]
    have := P516.subclock_interior t₁ t₂ t hlt h0 h1'
    exact h3 _ this.1 this.2

theorem ringFam_of {f : ST1.Sphere ≃ₜ ST1.Sphere} {R : ℝ} {r : RoundRing}
    (h : r.innerRatio * r.radius ≤ r.outerRatio * r.radius)
    (hR : Metric.closedBall r.center (r.outerRatio * r.radius) ⊆ Metric.ball 0 R) {γ : Curve ST1.Sphere}
    {p : Curve ℂ} (hp : p ∈ r.through) (he : ∀ t, f.symm (γ t) = pt (p t)) : γ ∈ ringFam f R r := by
  have hb : ∀ t, p t ∈ Metric.ball 0 R := fun t => hR ((through_bounds h hp).2.2 t).2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨pt (p t), mem_image_of_mem _ (hb t), by rw [← he, f.apply_symm_apply]⟩
  · convert hp using 1
    ext t
    change planeExtension R (f.symm (γ t)) = p t
    rw [he, P516.planeExtension_eq R _ (by simpa using (Metric.mem_ball.1 (hb t)).le)]

/-- Conversely the curves of the ring family are planar curves through the ring. -/
theorem of_ringFam {f : ST1.Sphere ≃ₜ ST1.Sphere} {R : ℝ} {r : RoundRing} {γ : Curve ST1.Sphere}
    (h : γ ∈ ringFam f R r) : ∃ p ∈ r.through, ∀ t, f.symm (γ t) = pt (p t) := by
  refine ⟨_, h.2, fun t => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := h.1 (mem_range_self t)
  change f.symm (γ t) = pt (planeExtension R (f.symm (γ t)))
  rw [← he, f.symm_apply_apply, P516.planeExtension_eq R z (by simpa using (Metric.mem_ball.1 hz).le)]

/-- The rings of `chartAllowedRing`. -/
def Allowed (R : ℝ) (z : ℂ) (s : ℝ) : Prop :=
  0 < s ∧ Metric.closedBall z (4 * s) ⊆ Metric.ball 0 R ∧ 0 ∉ Metric.closedBall z (4 * s) ∧
    1 ∉ Metric.closedBall z (4 * s)

/-- C8.4a from C8.4b on one sample: a curve with a fixed advance crosses one of finitely many rings. -/
theorem advance_of_rings {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere}
    (h : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ z s, Allowed n z s →
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (f j) n ⟨z, s, 1, 2⟩))
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ j in atTop, ENNReal.ofReal c ≤ extremalLength roundArea (advFam (f j) δ) := by
  classical
  obtain ⟨η, hη, hout⟩ := exists_outside hδ {pt 0, pt 1, OnePoint.infty}
  let K₀ : Set ST1.Sphere := {x | ∀ p ∈ ({pt 0, pt 1, OnePoint.infty} : Finset ST1.Sphere), η ≤ dist x p}
  have hK₀ : IsClosed K₀ := by
    simp only [K₀, ofPred_forall]
    exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hrange : K₀ ⊆ range (pt : ℂ → ST1.Sphere) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => have := hx OnePoint.infty (by simp); rw [dist_self] at this; linarith
    | coe w => exact ⟨w, rfl⟩
  let K : Set ℂ := pt ⁻¹' K₀
  have hK : IsCompact K := (P30.isOpenEmbedding_pt.isInducing.isCompact_preimage_iff hrange).2 hK₀.isCompact
  have hKO : K ⊆ ({0, 1}ᶜ : Set ℂ) := by
    intro w hw hw'
    rcases hw' with rfl | hw'
    · have := hw (pt 0) (by simp); rw [dist_self] at this; linarith
    · rw [mem_singleton_iff] at hw'; subst hw'
      have := hw (pt 1) (by simp); rw [dist_self] at this; linarith
  obtain ⟨ε, hε, hεO⟩ := hK.exists_cthickening_subset_open (Set.toFinite {(0 : ℂ), 1}).isClosed.isOpen_compl hKO
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff.1 (hK1.uniformContinuousOn_of_continuous
    (P30.isOpenEmbedding_pt.continuous.continuousOn)) (δ / 2) (by positivity)
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
  let s : ℝ := min ε (min 1 ρ) / 5
  have hs : 0 < s := by positivity
  have hs1 : 5 * s ≤ ε := by have := min_le_left ε (min 1 ρ); simp only [s]; linarith
  have hs2 : 5 * s ≤ 1 := by
    have := (min_le_right ε (min 1 ρ)).trans (min_le_left _ _); simp only [s]; linarith
  have hs3 : 5 * s ≤ ρ := by
    have := (min_le_right ε (min 1 ρ)).trans (min_le_right _ _); simp only [s]; linarith
  have hthick : ∀ w ∈ K, ∀ y, dist y w ≤ 4 * s → y ∈ Metric.cthickening ε K ∧ y ∈ Metric.cthickening 1 K :=
    fun w hw y hy => ⟨Metric.mem_cthickening_of_dist_le y w ε K hw (by linarith),
      Metric.mem_cthickening_of_dist_le y w 1 K hw (by linarith)⟩
  have hall : ∀ w ∈ K, Allowed n w s := by
    intro w hw
    refine ⟨hs, fun y hy => ?_, fun h0 => ?_, fun h1 => ?_⟩
    · have h1 := hM hw
      have h2 := dist_triangle y w 0
      rw [Metric.mem_closedBall] at h1 hy
      rw [Metric.mem_ball]; linarith
    · exact hεO (hthick w hw 0 h0).1 (by simp)
    · exact hεO (hthick w hw 1 h1).1 (by simp)
  obtain ⟨t, htK, htf, htc⟩ := hK.finite_cover_balls hs
  obtain ⟨c, hc, hring⟩ := h n
  let F := htf.toFinset
  have hsub : ∀ j, MandatorySubcrossing (advFam (f j) δ) (⋃ w ∈ F, ringFam (f j) n ⟨w, s, 1, 2⟩) := by
    rintro j γ ⟨a, b, hab⟩
    let β : Curve ST1.Sphere := (⟨(f j).symm, (f j).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ
    obtain ⟨u, hu⟩ := hout β a b hab
    have hu' : β u ∈ K₀ := hu
    obtain ⟨a₀, ha₀⟩ := hrange hu'
    have haK : a₀ ∈ K := by change pt a₀ ∈ K₀; rw [ha₀]; exact hu'
    obtain ⟨w, hwt, hw⟩ := mem_iUnion₂.1 (htc haK)
    have hfar : ∃ v, δ / 2 ≤ dist (β v) (β u) := by
      by_contra hcon
      push Not at hcon
      have h1 := dist_triangle_right (β a) (β b) (β u)
      have h2 := hcon a
      have h3 := hcon b
      have h4 : δ ≤ dist (β a) (β b) := hab
      linarith
    obtain ⟨v, hv⟩ := hfar
    have hvout : β v ∉ pt '' Metric.closedBall w (2 * s) := by
      rintro ⟨b₀, hb₀, hbe⟩
      rw [Metric.mem_closedBall] at hb₀
      rw [Metric.mem_ball] at hw
      have h1 := hunif b₀ (hthick w (htK hwt) b₀ (by linarith)).2 a₀ (hthick w (htK hwt) a₀ (by linarith)).2
        (by have := dist_triangle_right b₀ a₀ w; linarith)
      rw [ha₀, hbe] at h1
      linarith
    obtain ⟨g, hg, p, hp, he⟩ := crossing_sub β u v (z := w) (u := 1) (v := 2) hs one_lt_two
      ⟨a₀, by simpa using hw, ha₀⟩ hvout
    refine ⟨γ.comp g, mem_iUnion₂.2 ⟨w, htf.mem_toFinset.2 hwt, ?_⟩, g, hg, rfl⟩
    refine ringFam_of (by change 1 * s ≤ 2 * s; linarith) ?_ hp he
    exact (Metric.closedBall_subset_closedBall (by change 2 * s ≤ 4 * s; linarith)).trans
      (hall w (htK hwt)).2.1
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨1, one_pos, Eventually.of_forall fun j => ?_⟩
    have h1 := P30.comparison' roundArea (hsub j)
    refine le_trans ?_ h1
    rw [P571.extremalLength_eq P30.exists_density_round, hF]
    have : P571.mod roundArea (⋃ w ∈ (∅ : Finset ℂ), ringFam (f j) n ⟨w, s, 1, 2⟩) = 0 :=
      le_antisymm ((P571.mod_le (ρ := fun _ => 0) measurable_const (by simp)).trans (by simp)) bot_le
    rw [this]; simp
  · have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    refine ⟨c / F.card, by positivity, ?_⟩
    have h1 : ∀ᶠ j in atTop, ∀ w ∈ F, ENNReal.ofReal c ≤
        extremalLength roundArea (ringFam (f j) n ⟨w, s, 1, 2⟩) :=
      (Filter.eventually_all_finset F).2 fun w hw => hring w s (hall w (htK (htf.mem_toFinset.1 hw)))
    filter_upwards [h1] with j hj
    exact (extremalLength_biUnion P30.exists_density_round F hF _ hc hj).trans
      (P30.comparison' roundArea (hsub j))

end CriticalFK.P542
