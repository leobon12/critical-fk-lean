import CriticalFK.P2036Births

/-! P2036, part 4: the trunk of the tree (where small children accumulate) is the trunk of the branch, in the chart of the marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2036
open I01 P1153 P1374 K13
open P594 (perimOf)
open P1552 (sideIx Full Visits Marks track life)

variable {v : K13.Input} {D : Data} {V : S12.Address → Visit}

/-- The trunk of a nice branch is continuous before the end. -/
theorem track_cont {σ : Slice} {n j : ℕ} (N : P1860.NiceRun (branchOf σ n j)) :
    ContinuousOn (fun u : ℝ≥0 => (quantum σ n).embed ((branchOf σ n j).exploration.geometry.trunk u))
      {u | (u : ℝ≥0∞) < (branchOf σ n j).exploration.lifetime} := by
  have hl : ((branchOf σ n j).exploration.lifetime.toNNReal : ℝ≥0∞) = (branchOf σ n j).exploration.lifetime := ENNReal.coe_toNNReal N.dies.ne
  have h1 : ContinuousOn (S07.completedTrunk (branchOf σ n j)) {u | (u : ℝ≥0∞) < (branchOf σ n j).exploration.lifetime} :=
    N.trunk.1.mono fun u hu => ⟨zero_le, by rw [← ENNReal.coe_le_coe, hl]; exact le_of_lt hu⟩
  exact (quantum σ n).continuous_embed.comp_continuousOn (h1.congr fun u hu => (S07.completedTrunk_before _ _ hu).symm)

namespace Ready
variable (R : Ready v D V)
include R

/-- Between two times there are births of children with arbitrarily small perimeter. -/
theorem small_birth (a : S12.Address) {p q : ℝ≥0} (hpq : p < q) (hq : (q : ℝ≥0∞) < P1153.life (nd v a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ i s, p < τ ∧ τ < q ∧ perimOf (v.1 (P873.child a i)) < ε ∧ (V a).Cut D.1 i ((V a).start + τ, s) := by
  have hF := finite_big (path (nd v a)) q hε
  obtain ⟨y, hy, hyF⟩ := (Ioo_infinite hpq).exists_notMem_finite hF
  have hU : {z : ℝ≥0 | z ∈ Ioo p q ∧ z ∉ {τ | τ ≤ q ∧ ε ≤ |G (path (nd v a)) τ|}} ∈ 𝓝 y :=
    inter_mem (isOpen_Ioo.mem_nhds hy) (hF.isClosed.isOpen_compl.mem_nhds hyF)
  obtain ⟨l, u, hlu, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨p, hy.1⟩ ⟨q, hy.2⟩).1 hU
  obtain ⟨r₁, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (hlu.1.trans hlu.2))
  obtain ⟨r₂, h3, h4⟩ := exists_rat_btwn h2
  have hr0 : (0 : ℝ) ≤ r₁ := l.coe_nonneg.trans h1.le
  have hr2 : ENNReal.ofReal r₂ ≤ P1153.life (nd v a) := by
    have hu : u ≤ q := by
      by_contra h
      obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt (not_le.1 h) hlu.2 |>.trans_le le_rfl)
      have hz1' := max_lt_iff.1 hz1
      exact absurd (hsub ⟨hlu.1.trans hz1'.2, hz2⟩).1.2 (not_lt.2 hz1'.1.le)
    refine le_trans ?_ hq.le
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact h4.le.trans (NNReal.coe_le_coe.2 hu)
  obtain ⟨τ, ⟨h5, h6⟩, h7⟩ := R.facts.dense a r₁ r₂ (by exact_mod_cast hr0) (by exact_mod_cast h3) hr2
  obtain ⟨h8, h9⟩ := hsub ⟨NNReal.coe_lt_coe.1 (h1.trans h5), NNReal.coe_lt_coe.1 (h6.trans h4)⟩
  obtain ⟨i, hi⟩ := R.facts.jump a τ h7
  obtain ⟨⟨t, s⟩, h10, -⟩ := R.tour.cut a i
  have h11 : t = (V a).start + τ := R.time h10 h7 hi
  subst h11
  refine ⟨τ, i, s, h8.1, h8.2, ?_, h10⟩
  rw [hi]
  exact not_le.1 fun h => h9 ⟨h8.2.le, h⟩

/-- The cell of a child contains the point of the trunk at its birth. -/
theorem touch (hC : ∀ a, K13.core v a = closure ((quantum D.1 (V a).caller).embed '' (V a).part)) {a : S12.Address} {i : ℕ} {j : ℝ≥0 × S07.Side}
    (hj : (V a).Cut D.1 i j) : track D (V a).caller (V a).goal j.1 ∈ K13.core v (P873.child a i) := by
  obtain ⟨j', h1, h2⟩ := R.tour.cut a i
  obtain rfl := cut_unique hj h1
  rw [hC]
  exact R.tour.touches h2

/-- **The trunk.** -/
theorem trunk (hC : ∀ a, K13.core v a = closure ((quantum D.1 (V a).caller).embed '' (V a).part))
    (hP : ∀ a, frame v.2.1.1.1 '' placed v a = closure ((quantum D.1 (V a).caller).embed '' (V a).part)) (a : S12.Address) {s t : ℝ≥0}
    (hst : s < t) (ht : (((V a).start + t : ℝ≥0) : ℝ≥0∞) < life D (V a).caller (V a).goal) :
    P598.trunk .marks v a s t = track D (V a).caller (V a).goal '' Icc ((V a).start + s) ((V a).start + t) := by
  set T := track D (V a).caller (V a).goal with hT
  have hcont : ContinuousOn T (Icc ((V a).start + s) ((V a).start + t)) :=
    (track_cont (R.run a)).mono fun u hu => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu.2) ht
  have hK : IsCompact (T '' Icc ((V a).start + s) ((V a).start + t)) := isCompact_Icc.image_of_continuousOn hcont
  have hlt : (t : ℝ≥0∞) < P1153.life (nd v a) := (R.alive a t).2 ht
  have ek : ∀ i, P598.core .marks v (P598.kid a i) = K13.core v (P873.child a i) := fun i => by
    rw [show P598.kid a i = P873.child a i from P1860.kid_child a i]; rfl
  have en : ∀ i, P598.nodeAt v (P598.kid a i) = some (nd v (P873.child a i)) := fun i => by
    rw [show P598.kid a i = P873.child a i from P1860.kid_child a i]; exact R.at_nd _
  apply Subset.antisymm
  · intro z hz
    by_contra hn
    have hne : (T '' Icc ((V a).start + s) ((V a).start + t)).Nonempty := ⟨_, mem_image_of_mem _ ⟨le_rfl, by gcongr⟩⟩
    have hd := (hK.isClosed.notMem_iff_infDist_pos hne).1 hn
    set d := Metric.infDist z (T '' Icc ((V a).start + s) ((V a).start + t))
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (frame v.2.1.1.1).continuous) (d / 2) (half_pos hd)
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn hδ
    obtain ⟨A, hA⟩ := R.facts.mesh r (by exact_mod_cast hr0)
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ A, 0 < perimOf (v.1 b) → ε < perimOf (v.1 b) :=
      (Filter.eventually_all_finset A).2 fun b _ => by
        by_cases hb : 0 < perimOf (v.1 b)
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with ε h _ using h
        · exact .of_forall fun ε h => absurd h hb
    obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 := mem_iInter₂.1 hz ε hε0
    have hsub : (⋃ i ∈ {i | ∃ k τ c, P598.BornAt v a i k τ ∧ s < τ ∧ τ < t ∧ P598.nodeAt v (P598.kid a i) = some c ∧ P598.perimOf c < ε},
        P598.core .marks v (P598.kid a i)) ⊆ Metric.cthickening (d / 2) (T '' Icc ((V a).start + s) ((V a).start + t)) := by
      refine iUnion₂_subset ?_
      rintro i ⟨k, τ, c, hb, h2, h3, h4, h5⟩ y hy
      cases Option.some.inj ((en i).symm.trans h4)
      rw [R.perim_kid] at h5
      have h6 : P873.child a i ∉ A := fun h => absurd (hε _ h (R.perim_pos a i)) (not_lt.2 h5.le)
      have h7 := R.touch hC ((R.born a i k τ).1 hb)
      rw [ek] at hy
      rw [hC, ← hP] at hy h7
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨x', hx', hx⟩ := h7
      refine Metric.mem_cthickening_of_dist_le _ (T ((V a).start + τ)) _ _ (mem_image_of_mem _ ⟨by gcongr, by gcongr⟩) ?_
      change dist _ (track D (V a).caller (V a).goal ((V a).start + τ)) ≤ _
      rw [← hx]
      exact (hu ((hA _ h6 (y', x') hy' hx').trans_lt hr)).le
    have h2 := closure_minimal hsub Metric.isClosed_cthickening h1
    rw [Metric.cthickening_eq_preimage_infEDist] at h2
    have h3 : d ≤ d / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hd).le h2
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_iInter₂.2 fun ε hε => Metric.mem_closure_iff.2 fun η hη => ?_
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousOn_iff.1 hcont u hu η hη
    -- a short interval of times near u
    obtain ⟨u', rfl⟩ : ∃ u', u = (V a).start + u' := ⟨u - (V a).start, (add_tsub_cancel_of_le (le_self_add.trans hu.1)).symm⟩
    have hu' : u' ∈ Icc s t := ⟨le_of_add_le_add_left hu.1, le_of_add_le_add_left hu.2⟩
    obtain ⟨p, q, hpq, hsub⟩ : ∃ p q : ℝ≥0, p < q ∧ s ≤ p ∧ q ≤ t ∧ ∀ τ ∈ Ioo p q, dist τ u' < δ := by
      have h2 : u' ∈ closure (Ioo s t) := by rw [closure_Ioo hst.ne]; exact hu'
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 h2 δ hδ
      have hU : Ioo s t ∩ Metric.ball u' δ ∈ 𝓝 y := inter_mem (isOpen_Ioo.mem_nhds hy) (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_comm]))
      obtain ⟨l, r, hlr, hs⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨s, hy.1⟩ ⟨t, hy.2⟩).1 hU
      refine ⟨max l s, min r t, max_lt (lt_min (hlr.1.trans hlr.2) (hlr.1.trans hy.2)) (lt_min (hy.1.trans hlr.2) hst), le_max_right _ _, min_le_right _ _,
        fun τ hτ => (hs ⟨(le_max_left _ _).trans_lt hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).2⟩
    obtain ⟨τ, i, σ, h2, h3, h4, h5⟩ := R.small_birth a hpq ((ENNReal.coe_le_coe.2 hsub.2.1).trans_lt hlt) hε
    have h6 : s < τ := hsub.1.trans_lt h2
    have h7 : τ < t := h3.trans_le hsub.2.1
    obtain ⟨k, rfl⟩ : ∃ k, σ = sideIx k := by
      cases σ
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have h9 : P598.perimOf (nd v (P873.child a i)) < ε := by rw [R.perim_kid]; exact h4
    have h10 : T ((V a).start + τ) ∈ P598.core .marks v (P598.kid a i) := by
      have := R.touch hC h5
      rw [ek]; exact this
    have h11 := (R.born a i k τ).2 h5
    have h12 : i ∈ {i | ∃ k τ c, P598.BornAt v a i k τ ∧ s < τ ∧ τ < t ∧ P598.nodeAt v (P598.kid a i) = some c ∧ P598.perimOf c < ε} :=
      ⟨k, τ, _, h11, h6, h7, en i, h9⟩
    refine ⟨T ((V a).start + τ), mem_iUnion₂.2 ⟨i, h12, h10⟩, ?_⟩
    · rw [dist_comm]
      refine h1 _ ⟨by gcongr, by gcongr⟩ ?_
      have h8 := hsub.2.2 τ ⟨h2, h3⟩
      rw [NNReal.dist_eq] at h8 ⊢
      rwa [NNReal.coe_add, NNReal.coe_add, add_sub_add_left_eq_sub]

end Ready

/-- **`P1552.Marks` for one good sample.** -/
theorem marks_of {w : Full} {V : Visits} (F : TreeFacts w.1.1) (hN : ∀ n, Met w.2.1 n → P1860.NiceFan w.2.1 n) (hT : P1552.Tour w V) : Marks w V := by
  have R := Ready.of F hN hT
  have ek : ∀ a i, P598.kid a i = P873.child a i := P1860.kid_child
  refine ⟨fun a p hp => ?_, R.born, fun a u σ h => R.all h, fun a i u σ h => ?_, fun a s t hst ht =>
    R.trunk (fun b => (hT.2 b).2.1) (fun b => (hT.2 b).2.2) a hst ht⟩
  · cases Option.some.inj ((R.at_nd a).symm.trans hp)
    exact R.source a
  · rw [ek, show P598.nodeAt w.1.1 (P873.child a i) = some (nd w.1.1 (P873.child a i)) from R.at_nd _, Option.map_some]
    exact congrArg some ((R.shows _).sign.trans (R.sign h))

end CriticalFK.P2036
#print axioms CriticalFK.P2036.marks_of
