import CriticalFK.P302VarMeas

/-! P863: the count of a simple arc, with any exponent, by rational parameter intervals.
This is the argument of `P302VarMeas` with a free exponent and a free parameter interval. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology

namespace CriticalFK.P863

/-- The bound for disjoint connected subsets, with exponent `p`. -/
def PC (p : ℝ) (A : Set ℂ) : Prop := ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ D ∈ Ioo 0 D₀, ∀ 𝒜 : Finset (Set ℂ),
  (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ A ∧ D ≤ diam a) → (𝒜 : Set (Set ℂ)).PairwiseDisjoint id →
    (𝒜.card : ℝ) ≤ C * D ^ (-p)

theorem PC.mono {p : ℝ} {A B : Set ℂ} (h : PC p B) (hAB : A ⊆ B) : PC p A := by
  obtain ⟨C, D₀, hD₀, h1⟩ := h
  exact ⟨C, D₀, hD₀, fun D hD 𝒜 h𝒜 => h1 D hD 𝒜 fun a ha =>
    ⟨(h𝒜 a ha).1, (h𝒜 a ha).2.1.trans hAB, (h𝒜 a ha).2.2⟩⟩

/-- The same bound for disjoint rational parameter intervals, with rational constants. -/
def RC (v : ℝ → ℂ) (a b : ℚ) : Prop := ∃ (p : ℚ) (C n₀ : ℕ), (1 < p ∧ p < 2) ∧
  ∀ (N : ℕ) (u : Fin N → ℚ × ℚ) (D : ℚ), (0 < D ∧ (D : ℝ) < 1 / ((n₀ : ℝ) + 1)) →
    (∀ i, a ≤ (u i).1 ∧ (u i).1 ≤ (u i).2 ∧ (u i).2 ≤ b) →
    (Pairwise fun i j => Disjoint (Icc ((u i).1 : ℝ) (u i).2) (Icc ((u j).1 : ℝ) (u j).2)) →
    (∀ i, (D : ℝ) ≤ dist (v (u i).1) (v (u i).2)) → (N : ℝ) ≤ C * (D : ℝ) ^ (-(p : ℝ))

theorem rc_of_pc {v : ℝ → ℂ} {a b : ℚ} (hv : ContinuousOn v (Icc (a : ℝ) b))
    (hs : InjOn v (Icc (a : ℝ) b)) {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2)
    (h : PC p (v '' Icc (a : ℝ) b)) : RC v a b := by
  classical
  obtain ⟨C, D₀, hD₀, h1⟩ := h
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hD₀
  obtain ⟨M, hM⟩ := exists_nat_ge C
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp.2
  refine ⟨q, M, n₀, ⟨by exact_mod_cast hp.1.trans hq1, by exact_mod_cast hq2⟩,
    fun N u D hD hu hdis hc => ?_⟩
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD.1
  have hD1 : (D : ℝ) ≤ 1 := hD.2.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)])
  have hu' : ∀ i, (a : ℝ) ≤ (u i).1 ∧ ((u i).1 : ℝ) ≤ (u i).2 ∧ ((u i).2 : ℝ) ≤ b :=
    fun i => by exact_mod_cast hu i
  set I : Fin N → Set ℝ := fun i => Icc ((u i).1 : ℝ) (u i).2 with hI
  have hI1 : ∀ i, I i ⊆ Icc (a : ℝ) b :=
    fun i s hs => ⟨(hu' i).1.trans hs.1, hs.2.trans (hu' i).2.2⟩
  set A : Fin N → Set ℂ := fun i => v '' I i with hA
  have hdj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    (hdis hij).image hs (hI1 i) (hI1 j)
  have hne : ∀ i, (A i).Nonempty := fun i => (nonempty_Icc.2 (hu' i).2.1).image _
  have hinj : Function.Injective A := by
    intro i j hij
    by_contra hne'
    obtain ⟨x, hx⟩ := hne i
    exact Set.disjoint_left.1 (hdj i j hne') hx (hij ▸ hx)
  have := h1 D ⟨hD0, hD.2.trans hn₀⟩ (Finset.univ.image A) (by
    intro s hs'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs'
    refine ⟨⟨hne i, isPreconnected_Icc.image _ (hv.mono (hI1 i))⟩, image_mono (hI1 i), (hc i).trans ?_⟩
    exact dist_le_diam_of_mem ((isCompact_Icc.image_of_continuousOn hv).isBounded.subset (image_mono (hI1 i)))
      ⟨_, left_mem_Icc.2 (hu' i).2.1, rfl⟩ ⟨_, right_mem_Icc.2 (hu' i).2.1, rfl⟩) (by
    intro s hs' t ht hst
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs')
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact hdj i j fun h => hst (by rw [h]))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  refine this.trans ((mul_le_mul_of_nonneg_right hM (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hD0 hD1 (neg_le_neg hq1.le)) (Nat.cast_nonneg M)

theorem pc_of_rc {v : ℝ → ℂ} {a b : ℚ} (hv : ContinuousOn v (Icc (a : ℝ) b))
    (hs : InjOn v (Icc (a : ℝ) b)) (h : RC v a b) :
    ∃ p ∈ Ioo (1 : ℝ) 2, PC p (v '' Icc (a : ℝ) b) := by
  classical
  obtain ⟨p, C, n₀, hp, h1⟩ := h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast one_pos.trans hp.1
  refine ⟨p, ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩,
    C * 4 ^ (p : ℝ), 1 / ((n₀ : ℝ) + 1), by positivity, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  set J : Set ℂ → Set ℝ := fun s => Icc (a : ℝ) b ∩ v ⁻¹' s with hJ
  have hJo : ∀ s ∈ 𝒜, (J s).OrdConnected := fun s hs' =>
    (P302.preconn isCompact_Icc hv hs (h𝒜 s hs').1.isPreconnected (h𝒜 s hs').2.1).ordConnected
  have hJd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ≠ t → Disjoint (J s) (J t) := by
    intro s hs' t ht hst
    refine Set.disjoint_left.2 ?_
    rintro x ⟨-, hx⟩ ⟨-, hy⟩
    exact Set.disjoint_left.1 (hdis hs' ht hst) hx hy
  obtain ⟨D', hD'1, hD'2⟩ := exists_rat_btwn (show D / 4 < D / 3 by linarith)
  have hD'0 : (0 : ℝ) < D' := by linarith
  have hex : ∀ s : 𝒜, ∃ q : ℚ × ℚ, (q.1 : ℝ) ≤ q.2 ∧ (q.1 : ℝ) ∈ J s ∧ (q.2 : ℝ) ∈ J s ∧
      (D' : ℝ) ≤ dist (v q.1) (v q.2) := by
    rintro ⟨A, hA⟩
    have h2 : ∃ z ∈ A, ∃ w ∈ A, D / 2 ≤ dist z w := by
      by_contra hne
      push Not at hne
      have := diam_le_of_forall_dist_le (by positivity : 0 ≤ D / 2) fun z hz w hw => (hne z hz w hw).le
      linarith [(h𝒜 A hA).2.2]
    obtain ⟨z, hz, w, hw, hzw⟩ := h2
    obtain ⟨s, hs1, hvs⟩ := (h𝒜 A hA).2.1 hz
    obtain ⟨t, ht1, hvt⟩ := (h𝒜 A hA).2.1 hw
    have hsJ : s ∈ J A := ⟨hs1, show v s ∈ A from hvs ▸ hz⟩
    have htJ : t ∈ J A := ⟨ht1, show v t ∈ A from hvt ▸ hw⟩
    clear hs1 ht1
    wlog hst : s ≤ t generalizing s t z w with H
    · exact H w hw z hz (by rwa [dist_comm]) t hvt s hvs htJ hsJ (le_of_not_ge hst)
    have hlt : s < t := by
      refine lt_of_le_of_ne hst fun he => ?_
      rw [← hvs, ← hvt, he, dist_self] at hzw
      linarith
    have hsub : Icc s t ⊆ J A := (hJo A hA).out hsJ htJ
    obtain ⟨p, q, h3, h4, h5, h6, h7⟩ := P302.rational_near hlt
      (hv.mono fun x hx => (hsub hx).1) (show 0 < D / 12 by positivity)
    refine ⟨(p, q), h4.le, hsub ⟨h3.le, (h4.trans h5).le⟩, hsub ⟨(h3.trans h4).le, h5.le⟩, ?_⟩
    rw [hvs] at h6
    rw [hvt] at h7
    have h8 := dist_triangle4 z (v p) (v q) w
    rw [dist_comm z (v p)] at h8
    show (D' : ℝ) ≤ dist (v p) (v q)
    linarith
  choose q hq1 hq2 hq3 hq4 using hex
  set e := 𝒜.equivFin with he
  have hsub : ∀ s : 𝒜, Icc ((q s).1 : ℝ) (q s).2 ⊆ J s := fun s => (hJo s s.2).out (hq2 s) (hq3 s)
  have := h1 𝒜.card (fun i => q (e.symm i)) D' ⟨by exact_mod_cast hD'0, by linarith [hD.2]⟩ (fun i => by
      have h2 := (hq2 (e.symm i)).1.1
      have h3 := (hq3 (e.symm i)).1.2
      have h4 := hq1 (e.symm i)
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h4, by exact_mod_cast h3⟩) (fun i j hij => by
      refine (hJd _ (e.symm i).2 _ (e.symm j).2 fun h => hij ?_).mono (hsub _) (hsub _)
      exact e.symm.injective (Subtype.ext h)) (fun i => hq4 _)
  refine this.trans ?_
  have h2 : (D' : ℝ) ^ (-(p : ℝ)) ≤ (D / 4) ^ (-(p : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hD'1.le (by linarith)
  have h3 : (D / 4) ^ (-(p : ℝ)) = 4 ^ (p : ℝ) * D ^ (-(p : ℝ)) := by
    rw [Real.div_rpow hD0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  rw [h3] at h2
  calc (C : ℝ) * (D' : ℝ) ^ (-(p : ℝ)) ≤ C * (4 ^ (p : ℝ) * D ^ (-(p : ℝ))) := by gcongr
    _ = _ := by ring

end CriticalFK.P863
