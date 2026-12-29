import CriticalFK.P225Accessible
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N30_1ArcSphereChart
import MoT.Pf.S23_I1c
import MoT.ItemsSupB2

/-! Boundary limits of the inverse of a chart at the points where its image is
locally connected. -/
noncomputable section
open Set Topology Filter IGBlueprint
namespace CriticalFK.P225

/-- Arbitrarily small parts of `Ω` near `q` are connected. -/
def LocConn (Ω : Set Sph) (q : Sph) : Prop :=
  ∀ S ∈ 𝓝[Ω] q, ∃ C ∈ 𝓝[Ω] q, C ⊆ S ∧ IsPreconnected C

theorem LocConn.congr {A B O : Set Sph} {q : Sph} (h : LocConn A q) (hO : IsOpen O)
    (hq : q ∈ O) (he : A ∩ O = B ∩ O) : LocConn B q := by
  have : 𝓝[A] q = 𝓝[B] q := nhdsWithin_eq_nhdsWithin' (hO.mem_nhds hq) he
  unfold LocConn at h ⊢
  rwa [← this]

/-- The inverse of a closed chart has a limit at such a point of the closure. -/
theorem inverse_limit {f : SphereMap} {Ω : Region} (hf : Extended f half Ω) {q : Sph}
    (hq : q ∈ closure Ω) (hl : LocConn Ω q) :
    ∃ y ∈ closure half, f y = q ∧ Tendsto (InverseOn f half) (𝓝[Ω] q) (𝓝 y) := by
  have : NeBot (𝓝[Ω] q) := mem_closure_iff_nhdsWithin_neBot.1 hq
  let L := InverseOn f half
  let ι := {C : Set Sph // C ∈ 𝓝[Ω] q ∧ C ⊆ Ω ∧ IsPreconnected C}
  have : Nonempty ι := by
    obtain ⟨C, h1, h2, h3⟩ := hl Ω self_mem_nhdsWithin
    exact ⟨⟨C, h1, h2, h3⟩⟩
  let K : ι → Set Sph := fun C => closure (L '' C.1)
  have hLin : ∀ x ∈ Ω, L x ∈ half ∧ f (L x) = x := fun x hx => MoT.Items.Sup.inv_mem hf hx
  have hpre : IsPreconnected (⋂ i, K i) := by
    refine Lib.N11_4.isPreconnected_iInter_directed K ?_ (fun _ => isClosed_closure) ?_
    · intro A B
      obtain ⟨C, h1, h2, h3⟩ := hl _ (inter_mem A.2.1 B.2.1)
      exact ⟨⟨C, h1, (h2.trans inter_subset_left).trans A.2.2.1, h3⟩,
        closure_mono (image_mono (h2.trans inter_subset_left)),
        closure_mono (image_mono (h2.trans inter_subset_right))⟩
    · intro A
      exact (A.2.2.2.image _ ((MoT.Items.Sup.inv_cont hf).mono A.2.2.1)).closure
  have hhalf : (⋂ i, K i) ⊆ closure half := by
    intro y hy
    let i : ι := Classical.arbitrary ι
    refine closure_mono ?_ (mem_iInter.1 hy i)
    rintro _ ⟨x, hx, rfl⟩
    exact (hLin x (i.2.2.1 hx)).1
  have hval : ∀ y ∈ ⋂ i, K i, f y = q := by
    intro y hy
    by_contra hne
    obtain ⟨A, B, hA, hB, hyA, hqB, hd⟩ := t2_separation hne
    obtain ⟨C, h1, h2, h3⟩ := hl (Ω ∩ B)
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hqB)))
    have hyC := mem_iInter.1 hy ⟨C, h1, h2.trans inter_subset_left, h3⟩
    have hyc : ContinuousWithinAt f (L '' C) y :=
      (hf.2 y (hhalf hy)).mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact subset_closure (hLin x (h2 hx).1).1)
    have := hyc.mem_closure hyC (t := C) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [(hLin x (h2 hx).1).2]; exact hx)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 this A hA hyA
    exact disjoint_left.1 hd hz (h2 hzC).2
  have hclus : ∀ y, ClusterPt y (map L (𝓝[Ω] q)) → y ∈ ⋂ i, K i := by
    intro y hy
    refine mem_iInter.2 fun i => ?_
    exact mem_closure_iff_clusterPt.2 (hy.mono (le_principal_iff.2 (image_mem_map i.2.1)))
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map L (𝓝[Ω] q))
  have hyK := hclus y hy
  refine ⟨y, hhalf hyK, hval y hyK, ?_⟩
  refine le_nhds_of_unique_clusterPt fun z hz => ?_
  by_contra hne
  exact MoT.Sec23.not_const_on_connected hf hpre hhalf (hclus z hz) hyK hne q hval

/-- The limit is the only point of the closed half-plane over `q`. -/
theorem inverse_limit_unique {f : SphereMap} {Ω : Region} (hf : Extended f half Ω)
    {q x y : Sph} (hx : x ∈ closure half) (hfx : f x = q)
    (hy : Tendsto (InverseOn f half) (𝓝[Ω] q) (𝓝 y)) : x = y := by
  have : NeBot (𝓝[half] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto f (𝓝[half] x) (𝓝[Ω] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hfx]; exact (hf.2 x hx).mono subset_closure
    · exact eventually_mem_nhdsWithin.mono fun z hz => hf.1.2.2.1.mapsTo hz
  have h2 : Tendsto (fun z : Sph => z) (𝓝[half] x) (𝓝 y) := by
    refine (hy.comp h1).congr' ?_
    refine eventually_mem_nhdsWithin.mono fun z hz => ?_
    have hm := MoT.Items.Sup.inv_mem hf (hf.1.2.2.1.mapsTo hz)
    exact hf.1.2.2.1.injOn hm.1 hz hm.2
  exact tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h2

/-- A Jordan disk is locally connected at every point of its closure. -/
theorem jordan_locConn {U : Region} (hU : JordanDisk U) {q : Sph} (hq : q ∈ closure U) :
    LocConn U q := by
  obtain ⟨φ, hφ, hi⟩ := hU
  have hdisc : IsCompact (closure disc : Set Sph) := isClosed_closure.isCompact
  have himg : φ '' closure disc = closure U := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact closure_mono hφ.1.2.2.1.image_eq.subset
        (((hφ.2 x hx).mono subset_closure).mem_closure_image hx)
    · refine closure_minimal ?_ (hdisc.image_of_continuousOn hφ.2).isClosed
      rw [← hφ.1.2.2.1.image_eq]
      exact image_mono subset_closure
  obtain ⟨ξ, hξ, rfl⟩ := himg.symm ▸ hq
  have hcd : closure disc ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := by
    refine closure_minimal (image_mono Metric.ball_subset_closedBall) ?_
    exact ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  obtain ⟨z, -, rfl⟩ := hcd hξ
  intro S hS
  have h1 : Tendsto φ (𝓝[disc] (pt z)) (𝓝[U] (φ (pt z))) :=
    tendsto_nhdsWithin_iff.2 ⟨(hφ.2 _ hξ).mono subset_closure,
      eventually_mem_nhdsWithin.mono fun w hw => hφ.1.2.2.1.mapsTo hw⟩
  obtain ⟨O, hO, hzO, hOS⟩ := mem_nhdsWithin.1 (h1 hS)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) z hzO
  let B : Set ℂ := Metric.ball z r ∩ Metric.ball 0 1
  have hBd : pt '' B ⊆ disc := image_mono inter_subset_right
  refine ⟨φ '' (pt '' B), ?_, ?_, ?_⟩
  · have hBo : IsOpen (pt '' Metric.ball z r) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    let R := φ '' (closure disc \ pt '' Metric.ball z r)
    have hR : IsClosed R := ((hdisc.diff hBo).image_of_continuousOn
      (hφ.2.mono sdiff_subset)).isClosed
    have hz : φ (pt z) ∉ R := by
      rintro ⟨w, hw, e⟩
      exact hw.2 (hi hw.1 hξ e ▸ ⟨z, Metric.mem_ball_self hr, rfl⟩)
    refine mem_nhdsWithin.2 ⟨Rᶜ, hR.isOpen_compl, hz, ?_⟩
    rintro u ⟨hu, huU⟩
    obtain ⟨d, hd, rfl⟩ := hφ.1.2.2.1.surjOn huU
    have hdB : d ∈ pt '' Metric.ball z r := by
      by_contra hn
      exact hu ⟨d, ⟨subset_closure hd, hn⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hd
    obtain ⟨w', hw', e⟩ := hdB
    have e' : w' = w := OnePoint.coe_injective e
    subst e'
    exact ⟨pt w', ⟨w', ⟨hw', hw⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hOS ⟨hrO hw.1, w, hw.2, rfl⟩
  · refine IsPreconnected.image ?_ _ (hφ.2.mono (hBd.trans subset_closure))
    exact (((convex_ball z r).inter (convex_ball 0 1)).isPreconnected).image _
      OnePoint.continuous_coe.continuousOn

/-- Janiszewski's theorem gives local connectedness of the complement of `A`
at a point `q` near which `A` can be cut off along a connected set. -/
theorem compl_locConn {A : Set Sph} (hA : IsClosed A) (hAc : IsPreconnected Aᶜ) {z : ℂ}
    (hF : ∀ O : Set Sph, IsOpen O → pt z ∈ O →
      ∃ F : Set Sph, IsClosed F ∧ pt z ∉ F ∧ Oᶜ ⊆ F ∧ IsPreconnected (A ∩ F)) :
    LocConn Aᶜ (pt z) := by
  intro S hS
  obtain ⟨O, hO, hzO, hOS⟩ := mem_nhdsWithin.1 hS
  obtain ⟨F, hFc, hzF, hOF, hAF⟩ := hF O hO hzO
  obtain ⟨r, hr, hrF⟩ := Metric.isOpen_iff.1
    (hFc.isOpen_compl.preimage OnePoint.continuous_coe) z hzF
  let B : Set Sph := pt '' Metric.ball z r
  have hBo : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hBF : B ⊆ Fᶜ := by rintro _ ⟨w, hw, rfl⟩; exact hrF hw
  have hBc : IsPreconnected B := (convex_ball z r).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn
  have hBn : B ∈ 𝓝 (pt z) := hBo.mem_nhds ⟨z, Metric.mem_ball_self hr, rfl⟩
  have hBA : B ∩ Aᶜ ∈ 𝓝[Aᶜ] (pt z) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds hBn) self_mem_nhdsWithin
  rcases (B ∩ Aᶜ).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact ⟨∅, he ▸ hBA, empty_subset _, isPreconnected_empty⟩
  refine ⟨connectedComponentIn (A ∪ F)ᶜ a, mem_of_superset hBA ?_, ?_,
    isPreconnected_connectedComponentIn⟩
  · intro b hb
    obtain ⟨E, hE, haE, hbE, hd⟩ := Lib.N11_4Rba.jan_join hA hFc hAF hAc hBc
      disjoint_compl_left (disjoint_left.2 fun x hx => hBF hx) ha.2 hb.2 ha.1 hb.1
    exact hE.subset_connectedComponentIn haE (fun x hx => disjoint_left.1 hd hx) hbE
  · refine (connectedComponentIn_subset _ _).trans fun x hx => hOS ⟨?_, fun h => hx (Or.inl h)⟩
    by_contra h
    exact hx (Or.inr (hOF h))

end CriticalFK.P225
