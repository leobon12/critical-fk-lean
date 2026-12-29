import CriticalFK.P302VarMeas
import CriticalFK.P302WeldDefs

/-!
# P860: the count of the image of a chord, in rational run times

`TCq F X R` is the count, with exponent `127/64`, for a path given at rational times and a closed disc. It is a measurable
property (`measurable_tcq`); it follows from a count in another time parameter (`tcq_of_times`), and it gives the count for
connected sets (`cnt_of_tcq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint

namespace CriticalFK.P860

/-- The count for disjoint intervals with rational end points. -/
def TCq (F : ℚ → Sph) (X : ℂ) (R : ℝ) : Prop := ∃ C n₀ : ℕ, ∀ (N : ℕ) (u : Fin N → ℚ × ℚ) (D : ℚ),
  (0 < D ∧ (D : ℝ) < 1 / ((n₀ : ℝ) + 1)) → (∀ i, 0 ≤ (u i).1 ∧ (u i).1 ≤ (u i).2 ∧ (u i).2 ≤ 1) →
  (Pairwise fun i j => Disjoint (Icc ((u i).1 : ℝ) (u i).2) (Icc ((u j).1 : ℝ) (u j).2)) →
  (∀ i, (∀ q : ℚ, (u i).1 ≤ q → q ≤ (u i).2 → F q ∈ pt '' closedBall X R) ∧
    (D : ℝ) ≤ dist (value (F (u i).1)) (value (F (u i).2))) → (N : ℝ) ≤ C * (D : ℝ) ^ (-(127 / 64 : ℝ))

theorem measurable_tcq {α : Type*} [MeasurableSpace α] {F : ℚ → α → Sph} (hF : ∀ q, Measurable (F q)) (X : ℂ) (R : ℝ) :
    Measurable fun a => TCq (fun q => F q a) X R := by
  have : BorelSpace Sph := ⟨rfl⟩
  have h1 : ∀ q : ℚ, Measurable fun a => F q a ∈ pt '' closedBall X R := fun q =>
    measurableSet_setOfPred.1 (hF q (P302.isClosed_pt (isCompact_closedBall X R)).measurableSet)
  have hv : ∀ q : ℚ, Measurable fun a => value (F q a) := fun q =>
    Lib.N34_4.OfChordMeas.measurable_value.comp (hF q)
  have h2 : ∀ (D p q : ℚ), Measurable fun a => (D : ℝ) ≤ dist (value (F p a)) (value (F q a)) := fun D p q =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const ((hv p).dist (hv q)))
  unfold TCq
  refine Measurable.exists fun C => Measurable.exists fun n₀ => Measurable.forall fun N => Measurable.forall fun u =>
    Measurable.forall fun D => Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const
      (Measurable.imp (Measurable.forall fun i => Measurable.and (Measurable.forall fun q =>
        Measurable.imp measurable_const (Measurable.imp measurable_const (h1 q))) (h2 D _ _)) measurable_const)))

/-- `value` on a time set where the path is in a plane set. -/
theorem value_path {γ : ℝ → Sph} {K : Set ℂ} {I : Set ℝ} (hγ : ContinuousOn γ I) (h : ∀ s ∈ I, γ s ∈ pt '' K) :
    ContinuousOn (fun s => value (γ s)) I ∧ ∀ s ∈ I, pt (value (γ s)) = γ s ∧ value (γ s) ∈ K := by
  have h1 : ∀ s ∈ I, pt (value (γ s)) = γ s ∧ value (γ s) ∈ K := by
    intro s hs
    obtain ⟨z, hz, he⟩ := h s hs
    rw [← he]
    exact ⟨rfl, hz⟩
  refine ⟨?_, h1⟩
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
  exact hγ.congr fun s hs => (h1 s hs).1

/-- From rational times to all times. -/
theorem all_times {γ : ℝ → Sph} (hγ : ContinuousOn γ unitInterval) {K : Set ℂ} (hK : IsCompact K) {p q : ℚ}
    (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) (h : ∀ r : ℚ, p ≤ r → r ≤ q → γ r ∈ pt '' K) :
    ∀ s ∈ Icc (p : ℝ) q, γ s ∈ pt '' K := by
  intro s hs
  have h0' : (0 : ℝ) ≤ p := by exact_mod_cast h0
  have h1' : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  rcases (hs.1.trans hs.2).eq_or_lt with he | hlt
  · obtain rfl : s = p := le_antisymm (hs.2.trans he.ge) hs.1
    exact h _ le_rfl hpq
  have hcl : s ∈ closure (Ioo (p : ℝ) q ∩ range ((↑) : ℚ → ℝ)) := by
    have h2 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Ioo (a := (p : ℝ)) (b := q))
    have h3 := closure_minimal h2 isClosed_closure
    rw [closure_Ioo hlt.ne] at h3
    exact h3 hs
  have hcl2 : IsClosed (unitInterval ∩ γ ⁻¹' (pt '' K)) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc (P302.isClosed_pt hK)
  refine (hcl2.closure_subset_iff.2 ?_ hcl).2
  rintro _ ⟨h2, r, rfl⟩
  exact ⟨⟨h0'.trans h2.1.le, h2.2.le.trans h1'⟩, h r (by exact_mod_cast h2.1.le) (by exact_mod_cast h2.2.le)⟩

/-- **Change of the time parameter.** `r` is the path on `[0,1]`, `g` the same curve in another time. -/
theorem tcq_of_times {r g : ℝ → Sph} {F : Sph → Sph} {N : ℝ} {X : ℂ} {R C D₀ : ℝ} (hD₀ : 0 < D₀)
    (hr : ContinuousOn r unitInterval) (hri : InjOn r unitInterval) (hFr : ContinuousOn (fun s => F (r s)) unitInterval)
    (hg : ContinuousOn g (Icc 0 N)) (hgi : InjOn g (Icc 0 N))
    (hcov : ∀ s ∈ unitInterval, F (r s) ∈ pt '' closedBall X R → r s ∈ g '' Icc 0 N)
    (h : ∀ (n : ℕ) (a b : Fin n → ℝ) (D : ℝ), 0 < D → D < D₀ →
      (Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) →
      (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ N ∧ (∀ t ∈ Icc (a i) (b i), F (g t) ∈ pt '' closedBall X R) ∧
        D ≤ dist (value (F (g (a i)))) (value (F (g (b i))))) → (n : ℝ) ≤ C * D ^ (-(127 / 64 : ℝ))) :
    TCq (fun q => F (r q)) X R := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hD₀
  obtain ⟨M, hM⟩ := exists_nat_ge C
  refine ⟨M, n₀, fun n u D hD hu hdis hc => ?_⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD.1
  have hu' : ∀ i, (0 : ℝ) ≤ (u i).1 ∧ ((u i).1 : ℝ) ≤ (u i).2 ∧ ((u i).2 : ℝ) ≤ 1 := fun i => by exact_mod_cast hu i
  set I : Fin n → Set ℝ := fun i => Icc ((u i).1 : ℝ) (u i).2 with hI
  have hI1 : ∀ i, I i ⊆ unitInterval := fun i s hs => ⟨(hu' i).1.trans hs.1, hs.2.trans (hu' i).2.2⟩
  have hrun : ∀ i, ∀ s ∈ I i, F (r s) ∈ pt '' closedBall X R := fun i =>
    all_times hFr (isCompact_closedBall X R) (hu i).1 (hu i).2.1 (hu i).2.2 (hc i).1
  set J : Fin n → Set ℝ := fun i => Icc 0 N ∩ g ⁻¹' (r '' I i) with hJ
  have hJo : ∀ i, (J i).OrdConnected := fun i => by
    refine (P302.preconn isCompact_Icc hg hgi (isPreconnected_Icc.image _ (hr.mono (hI1 i))) ?_).ordConnected
    rintro _ ⟨s, hs, rfl⟩
    exact hcov s (hI1 i hs) (hrun i s hs)
  have hJd : ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨-, s, hs, hs'⟩ ⟨-, t, ht, ht'⟩
    obtain rfl : s = t := hri (hI1 i hs) (hI1 j ht) (hs'.trans ht'.symm)
    exact Set.disjoint_left.1 (hdis hij) hs ht
  have hex : ∀ i, ∃ p : ℝ × ℝ, p.1 ≤ p.2 ∧ p.1 ∈ J i ∧ p.2 ∈ J i ∧
      (D : ℝ) ≤ dist (value (F (g p.1))) (value (F (g p.2))) := by
    intro i
    have h1 : ((u i).1 : ℝ) ∈ I i := left_mem_Icc.2 (hu' i).2.1
    have h2 : ((u i).2 : ℝ) ∈ I i := right_mem_Icc.2 (hu' i).2.1
    obtain ⟨s, hs, hs'⟩ := hcov _ (hI1 i h1) (hrun i _ h1)
    obtain ⟨t, ht, ht'⟩ := hcov _ (hI1 i h2) (hrun i _ h2)
    have hsJ : s ∈ J i := ⟨hs, _, h1, hs'.symm⟩
    have htJ : t ∈ J i := ⟨ht, _, h2, ht'.symm⟩
    have hd := (hc i).2
    simp only at hd
    rw [← hs', ← ht'] at hd
    rcases le_total s t with hst | hst
    · exact ⟨(s, t), hst, hsJ, htJ, hd⟩
    · exact ⟨(t, s), hst, htJ, hsJ, by rwa [dist_comm] at hd⟩
  choose p hp1 hp2 hp3 hp4 using hex
  have hsub : ∀ i, Icc (p i).1 (p i).2 ⊆ J i := fun i => (hJo i).out (hp2 i) (hp3 i)
  refine (h n (fun i => (p i).1) (fun i => (p i).2) D hD0 (hD.2.trans hn₀)
    (fun i j hij => (hJd i j hij).mono (hsub i) (hsub j))
    fun i => ⟨(hp2 i).1.1, hp1 i, (hp3 i).1.2, fun t ht => ?_, hp4 i⟩).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))
  obtain ⟨-, s, hs, hs'⟩ := hsub i ht
  rw [← hs']
  exact hrun i s hs

/-- **The count for connected sets.** -/
theorem cnt_of_tcq {γ : ℝ → Sph} (hγ : ContinuousOn γ unitInterval) (hi : InjOn γ unitInterval) {X : ℂ} {R : ℝ}
    (h : TCq (fun q => γ q) X R) :
    ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ D ∈ Ioo 0 D₀, ∀ 𝒜 : Finset (Set ℂ),
      (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ pt ⁻¹' (γ '' unitInterval) ∩ closedBall X R ∧ D ≤ diam a) →
      (𝒜 : Set (Set ℂ)).PairwiseDisjoint id → (𝒜.card : ℝ) ≤ C * D ^ (-(127 / 64 : ℝ)) := by
  classical
  obtain ⟨C, n₀, h1⟩ := h
  refine ⟨C * 4 ^ (127 / 64 : ℝ), 1 / ((n₀ : ℝ) + 1), by positivity, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  set J : Set ℂ → Set ℝ := fun a => unitInterval ∩ γ ⁻¹' (pt '' a) with hJ
  have hJo : ∀ a ∈ 𝒜, (J a).OrdConnected := fun a ha => by
    refine (P302.preconn isCompact_Icc hγ hi ((h𝒜 a ha).1.isPreconnected.image pt OnePoint.continuous_coe.continuousOn) ?_).ordConnected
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
      (D' : ℝ) ≤ dist (value (γ p.1)) (value (γ p.2)) := by
    rintro ⟨a, ha⟩
    have h2 : ∃ z ∈ a, ∃ w ∈ a, D / 2 ≤ dist z w := by
      by_contra hne
      push Not at hne
      have := diam_le_of_forall_dist_le (by positivity : 0 ≤ D / 2) fun z hz w hw => (hne z hz w hw).le
      linarith [(h𝒜 a ha).2.2]
    obtain ⟨z, hz, w, hw, hzw⟩ := h2
    obtain ⟨s, hs1, hs2⟩ : ∃ s ∈ unitInterval, γ s = pt z := ((h𝒜 a ha).2.1 hz).1
    obtain ⟨t, ht1, ht2⟩ : ∃ s ∈ unitInterval, γ s = pt w := ((h𝒜 a ha).2.1 hw).1
    have hsJ : s ∈ J a := ⟨hs1, z, hz, hs2.symm⟩
    have htJ : t ∈ J a := ⟨ht1, w, hw, ht2.symm⟩
    have hvs : value (γ s) = z := by rw [hs2]; rfl
    have hvt : value (γ t) = w := by rw [ht2]; rfl
    clear hs2 ht2 hs1 ht1
    wlog hst : s ≤ t generalizing s t z w with H
    · exact H w hw z hz (by rwa [dist_comm]) t s htJ hsJ hvt hvs (le_of_not_ge hst)
    have hlt : s < t := by
      refine lt_of_le_of_ne hst fun he => ?_
      rw [← hvs, ← hvt, he, dist_self] at hzw
      linarith
    have hsub : Icc s t ⊆ J a := (hJo a ha).out hsJ htJ
    obtain ⟨p, q, h3, h4, h5, h6, h7⟩ := P302.rational_near hlt
      (value_path (hγ.mono fun x hx => (hsub hx).1) fun x hx => (hsub hx).2).1 (show 0 < D / 12 by positivity)
    refine ⟨(p, q), h4.le, hsub ⟨h3.le, (h4.trans h5).le⟩, hsub ⟨(h3.trans h4).le, h5.le⟩, ?_⟩
    simp only [hvs] at h6
    simp only [hvt] at h7
    have h8 := dist_triangle4 z (value (γ p)) (value (γ q)) w
    rw [dist_comm z (value _)] at h8
    show (D' : ℝ) ≤ dist (value (γ p)) (value (γ q))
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
  have h2 : (D' : ℝ) ^ (-(127 / 64 : ℝ)) ≤ (D / 4) ^ (-(127 / 64 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hD'1.le (by norm_num)
  have h3 : (D / 4) ^ (-(127 / 64 : ℝ)) = 4 ^ (127 / 64 : ℝ) * D ^ (-(127 / 64 : ℝ)) := by
    rw [Real.div_rpow hD0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  rw [h3] at h2
  calc (C : ℝ) * (D' : ℝ) ^ (-(127 / 64 : ℝ)) ≤ C * (4 ^ (127 / 64 : ℝ) * D ^ (-(127 / 64 : ℝ))) := by gcongr
    _ = _ := by ring

end CriticalFK.P860
