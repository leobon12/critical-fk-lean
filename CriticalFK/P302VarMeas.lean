import CriticalFK.P302VarSet
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N34_4OfChordMeas

/-!
# P302: the count as a Borel property of a simple curve
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint

namespace CriticalFK.P302

/-- The count for disjoint intervals with rational end points. -/
def TC (K : Set ℂ) (c : Curve) : Prop := ∃ C n₀ : ℕ, ∀ (N : ℕ) (u : Fin N → ℚ × ℚ) (D : ℚ),
  (0 < D ∧ (D : ℝ) < 1 / ((n₀ : ℝ) + 1)) → (∀ i, 0 ≤ (u i).1 ∧ (u i).1 ≤ (u i).2 ∧ (u i).2 ≤ 1) →
  (Pairwise fun i j => Disjoint (Icc ((u i).1 : ℝ) (u i).2) (Icc ((u j).1 : ℝ) (u j).2)) →
  (∀ i, (∀ q : ℚ, (u i).1 ≤ q → q ≤ (u i).2 → c.run q ∈ pt '' K) ∧
    (D : ℝ) ≤ dist (value (c.run (u i).1)) (value (c.run (u i).2))) → (N : ℝ) ≤ C * (D : ℝ) ^ (-(15 / 8 : ℝ))

theorem isClosed_pt {K : Set ℂ} (hK : IsCompact K) : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed

theorem measurable_tc {K : Set ℂ} (hK : IsCompact K) : Measurable (TC K) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have h1 : ∀ q : ℚ, Measurable fun c : Curve => c.run q ∈ pt '' K := fun q =>
    measurableSet_setOfPred.1 (Lib.N10_9Fin.measurable_run (q : ℝ) (isClosed_pt hK).measurableSet)
  have hv : ∀ q : ℚ, Measurable fun c : Curve => value (c.run q) := fun q =>
    Lib.N34_4.OfChordMeas.measurable_value.comp (Lib.N10_9Fin.measurable_run (q : ℝ))
  have h2 : ∀ (D p q : ℚ), Measurable fun c : Curve => (D : ℝ) ≤ dist (value (c.run p)) (value (c.run q)) := fun D p q =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const ((hv p).dist (hv q)))
  unfold TC
  refine Measurable.exists fun C => Measurable.exists fun n₀ => Measurable.forall fun N => Measurable.forall fun u =>
    Measurable.forall fun D => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const
      (Measurable.imp (Measurable.forall fun i => Measurable.and (Measurable.forall fun q =>
        Measurable.imp measurable_const (Measurable.imp measurable_const (h1 q))) (h2 D _ _)) measurable_const)))

/-- `value ∘ run` on a time set where the curve is in `K`. -/
theorem value_run {c : Curve} {K : Set ℂ} {I : Set ℝ} (h : ∀ s ∈ I, c.run s ∈ pt '' K) :
    ContinuousOn (fun s => value (c.run s)) I ∧ ∀ s ∈ I, pt (value (c.run s)) = c.run s ∧ value (c.run s) ∈ K := by
  have h1 : ∀ s ∈ I, pt (value (c.run s)) = c.run s ∧ value (c.run s) ∈ K := by
    intro s hs
    obtain ⟨z, hz, he⟩ := h s hs
    rw [← he]
    exact ⟨rfl, hz⟩
  refine ⟨?_, h1⟩
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
  exact (Lib.N17_2Window.continuous_run c).continuousOn.congr fun s hs => (h1 s hs).1

/-- The count of the trace gives the count for rational intervals. -/
theorem tc_of_cnt {c : Curve} (hs : c.Simple) {K : Set ℂ} (hK : IsCompact K) (h : Cnt (c.finiteTrace ∩ K)) : TC K c := by
  classical
  obtain ⟨C, D₀, hD₀, h1⟩ := h
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hD₀
  obtain ⟨M, hM⟩ := exists_nat_ge C
  refine ⟨M, n₀, fun N u D hD hu hdis hc => ?_⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD.1
  have hu' : ∀ i, (0 : ℝ) ≤ (u i).1 ∧ ((u i).1 : ℝ) ≤ (u i).2 ∧ ((u i).2 : ℝ) ≤ 1 := fun i => by exact_mod_cast hu i
  set I : Fin N → Set ℝ := fun i => Icc ((u i).1 : ℝ) (u i).2 with hI
  have hrun : ∀ i, ∀ s ∈ I i, c.run s ∈ pt '' K := by
    intro i s hs
    rcases (hs.1.trans hs.2).eq_or_lt with he | hlt
    · obtain rfl : s = (u i).1 := le_antisymm (hs.2.trans he.ge) hs.1
      exact (hc i).1 _ le_rfl (hu i).2.1
    have hcl : s ∈ closure (Ioo ((u i).1 : ℝ) (u i).2 ∩ range ((↑) : ℚ → ℝ)) := by
      have h2 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Ioo (a := ((u i).1 : ℝ)) (b := (u i).2))
      have h3 := closure_minimal h2 isClosed_closure
      rw [closure_Ioo hlt.ne] at h3
      exact h3 hs
    exact ((isClosed_pt hK).preimage (Lib.N17_2Window.continuous_run c)).closure_subset_iff.2 (by
      rintro _ ⟨h2, q, rfl⟩
      exact (hc i).1 q (by exact_mod_cast h2.1.le) (by exact_mod_cast h2.2.le)) hcl
  have hv := fun i => value_run (hrun i)
  set a : Fin N → Set ℂ := fun i => (fun s => value (c.run s)) '' I i with ha
  have hI1 : ∀ i, I i ⊆ unitInterval := fun i s hs => ⟨(hu' i).1.trans hs.1, hs.2.trans (hu' i).2.2⟩
  have hdj : ∀ i j, i ≠ j → Disjoint (a i) (a j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs', rfl⟩ ⟨t, ht, he⟩
    have h2 : c.run t = c.run s := by
      rw [← ((hv i).2 s hs').1, ← ((hv j).2 t ht).1]; exact congrArg pt he
    have h3 := hs (hI1 j ht) (hI1 i hs') h2
    exact Set.disjoint_left.1 (hdis hij) hs' (h3 ▸ ht)
  have hne : ∀ i, (a i).Nonempty := fun i => (nonempty_Icc.2 (hu' i).2.1).image _
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne'
    obtain ⟨x, hx⟩ := hne i
    exact Set.disjoint_left.1 (hdj i j hne') hx (hij ▸ hx)
  have := h1 D ⟨hD0, hD.2.trans hn₀⟩ (Finset.univ.image a) (by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨⟨hne i, isPreconnected_Icc.image _ (hv i).1⟩, ?_, (hc i).2.trans ?_⟩
    · rintro _ ⟨s, hs', rfl⟩
      exact ⟨⟨s, hI1 i hs', ((hv i).2 s hs').1.symm⟩, ((hv i).2 s hs').2⟩
    · refine dist_le_diam_of_mem (hK.isBounded.subset ?_) ⟨_, left_mem_Icc.2 (hu' i).2.1, rfl⟩ ⟨_, right_mem_Icc.2 (hu' i).2.1, rfl⟩
      rintro _ ⟨s, hs', rfl⟩
      exact ((hv i).2 s hs').2) (by
    intro b hb b' hb' hbb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
    exact hdj i j fun h => hbb (by rw [h]))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (mul_le_mul_of_nonneg_right hM (by positivity))

/-- Rational times near two given times at which the path is almost at the given points. -/
theorem rational_near {v : ℝ → ℂ} {s t : ℝ} (hst : s < t) (hv : ContinuousOn v (Icc s t)) {e : ℝ} (he : 0 < e) :
    ∃ p q : ℚ, s < p ∧ (p : ℝ) < q ∧ (q : ℝ) < t ∧ dist (v p) (v s) < e ∧ dist (v q) (v t) < e := by
  obtain ⟨d₁, hd₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hv s (left_mem_Icc.2 hst.le)) e he
  obtain ⟨d₂, hd₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hv t (right_mem_Icc.2 hst.le)) e he
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show s < min (s + d₁) ((s + t) / 2) from lt_min (by linarith) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t - d₂) ((s + t) / 2) < t from max_lt (by linarith) (by linarith))
  have a1 := hp2.trans_le (min_le_left _ _)
  have a2 := hp2.trans_le (min_le_right _ _)
  have b1 := (le_max_left _ _).trans_lt hq1
  have b2 := (le_max_right _ _).trans_lt hq1
  refine ⟨p, q, hp1, a2.trans b2, hq2, h1 ⟨hp1.le, by linarith⟩ ?_, h2 ⟨by linarith, hq2.le⟩ ?_⟩
  · rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  · rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

/-- The count for rational intervals gives the count of the trace. -/
theorem cnt_of_tc {c : Curve} (hs : c.Simple) {K : Set ℂ} (h : TC K c) : Cnt (c.finiteTrace ∩ K) := by
  classical
  obtain ⟨C, n₀, h1⟩ := h
  refine ⟨C * 4 ^ (15 / 8 : ℝ), 1 / ((n₀ : ℝ) + 1), by positivity, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  have hrc := Lib.N17_2Window.continuous_run c
  set J : Set ℂ → Set ℝ := fun a => unitInterval ∩ c.run ⁻¹' (pt '' a) with hJ
  have hJo : ∀ a ∈ 𝒜, (J a).OrdConnected := fun a ha => by
    refine (preconn isCompact_Icc hrc.continuousOn hs ((h𝒜 a ha).1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn) ?_).ordConnected
    rintro _ ⟨z, hz, rfl⟩
    exact ((h𝒜 a ha).2.1 hz).1
  have hJd : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → Disjoint (J a) (J b) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro x ⟨-, z, hz, hz'⟩ ⟨-, y, hy, hy'⟩
    obtain rfl : y = z := OnePoint.coe_injective (hy'.trans hz'.symm)
    exact Set.disjoint_left.1 (hdis ha hb hab) hz hy
  obtain ⟨D', hD'1, hD'2⟩ := exists_rat_btwn (show D / 4 < D / 3 by linarith)
  have hD'0 : (0 : ℝ) < D' := by linarith
  have hex : ∀ a : 𝒜, ∃ p : ℚ × ℚ, (p.1 : ℝ) ≤ p.2 ∧ (p.1 : ℝ) ∈ J a ∧ (p.2 : ℝ) ∈ J a ∧
      (D' : ℝ) ≤ dist (value (c.run p.1)) (value (c.run p.2)) := by
    rintro ⟨a, ha⟩
    have h2 : ∃ z ∈ a, ∃ w ∈ a, D / 2 ≤ dist z w := by
      by_contra hne
      push Not at hne
      have := diam_le_of_forall_dist_le (by positivity : 0 ≤ D / 2) fun z hz w hw => (hne z hz w hw).le
      linarith [(h𝒜 a ha).2.2]
    obtain ⟨z, hz, w, hw, hzw⟩ := h2
    obtain ⟨s, hs1, hs2⟩ : ∃ s ∈ unitInterval, c.run s = pt z := ((h𝒜 a ha).2.1 hz).1
    obtain ⟨t, ht1, ht2⟩ : ∃ s ∈ unitInterval, c.run s = pt w := ((h𝒜 a ha).2.1 hw).1
    have hsJ : s ∈ J a := ⟨hs1, z, hz, hs2.symm⟩
    have htJ : t ∈ J a := ⟨ht1, w, hw, ht2.symm⟩
    have hvs : value (c.run s) = z := by rw [hs2]; rfl
    have hvt : value (c.run t) = w := by rw [ht2]; rfl
    clear hs2 ht2 hs1 ht1
    wlog hst : s ≤ t generalizing s t z w with H
    · exact H w hw z hz (by rwa [dist_comm]) t s htJ hsJ hvt hvs (le_of_not_ge hst)
    have hlt : s < t := by
      refine lt_of_le_of_ne hst fun he => ?_
      rw [← hvs, ← hvt, he, dist_self] at hzw
      linarith
    have hsub : Icc s t ⊆ J a := (hJo a ha).out hsJ htJ
    obtain ⟨p, q, h3, h4, h5, h6, h7⟩ := rational_near hlt (value_run fun x hx => (hsub hx).2).1 (show 0 < D / 12 by positivity)
    refine ⟨(p, q), h4.le, hsub ⟨h3.le, (h4.trans h5).le⟩, hsub ⟨(h3.trans h4).le, h5.le⟩, ?_⟩
    simp only [hvs] at h6
    simp only [hvt] at h7
    have h8 := dist_triangle4 z (value (c.run p)) (value (c.run q)) w
    rw [dist_comm z (value _)] at h8
    show (D' : ℝ) ≤ dist (value (c.run p)) (value (c.run q))
    linarith
  choose p hp1 hp2 hp3 hp4 using hex
  set e := 𝒜.equivFin with he
  have hsub : ∀ a : 𝒜, Icc ((p a).1 : ℝ) (p a).2 ⊆ J a := fun a => (hJo a a.2).out (hp2 a) (hp3 a)
  have := h1 𝒜.card (fun i => p (e.symm i)) D' ⟨by exact_mod_cast hD'0, by linarith [hD.2]⟩ (fun i => by
      have h2 := (hp2 (e.symm i)).1.1
      have h3 := (hp3 (e.symm i)).1.2
      have h4 := hp1 (e.symm i)
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h4, by exact_mod_cast h3⟩) (fun i j hij => by
      refine (hJd _ (e.symm i).2 _ (e.symm j).2 fun h => hij ?_).mono (hsub _) (hsub _)
      exact e.symm.injective (Subtype.ext h)) (fun i => ⟨fun q hq1 hq2 => by
      obtain ⟨-, z, hz, hz'⟩ := hsub (e.symm i) (show (q : ℝ) ∈ Icc _ _ from ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩)
      exact ⟨z, ((h𝒜 _ (e.symm i).2).2.1 hz).2, hz'⟩, hp4 _⟩)
  refine this.trans ?_
  have h2 : (D' : ℝ) ^ (-(15 / 8 : ℝ)) ≤ (D / 4) ^ (-(15 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hD'1.le (by norm_num)
  have h3 : (D / 4) ^ (-(15 / 8 : ℝ)) = 4 ^ (15 / 8 : ℝ) * D ^ (-(15 / 8 : ℝ)) := by
    rw [Real.div_rpow hD0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  rw [h3] at h2
  calc (C : ℝ) * (D' : ℝ) ^ (-(15 / 8 : ℝ)) ≤ C * (4 ^ (15 / 8 : ℝ) * D ^ (-(15 / 8 : ℝ))) := by gcongr
    _ = _ := by ring

end CriticalFK.P302
