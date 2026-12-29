import CriticalFK.P1485Ring
import CriticalFK.P579Plan

/-! P1485: `P579.GapCorridor`. Every point of the sphere has a small ring of four port regions; by
compactness finitely many rings suffice. A connected set from `N` to `F` has a point at distance
`ε/2` from `N`, and it cannot leave the ring around this point. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P1485
open P579

/-- **The ring on the sphere.** -/
theorem ring_at (x : ST1.Sphere) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (u : Fin 4 → PortRegion) (V : Set ST1.Sphere), IsOpen V ∧ x ∈ V ∧ V ⊆ ball x ρ ∧
      (∀ k, (u k).Valid ∧ (u k).1 ⊆ ball x ρ) ∧
      ∀ c : Fin 4 → C(unitInterval, ST1.Sphere),
        (∀ k, c k 0 ∈ (u k).2.1 ∧ c k 1 ∈ (u k).2.2 ∧ range (c k) ⊆ (u k).1) →
        ∀ S : Set ST1.Sphere, IsPreconnected S → (S ∩ V).Nonempty → ¬ S ⊆ ball x ρ →
          ∃ k, (S ∩ range (c k)).Nonempty := by
  obtain ⟨χ, -, hχ⟩ := P350.exists_chart x
  let φ : ℂ → ST1.Sphere := fun z => χ (IGBlueprint.pt z)
  have hφ : IsOpenEmbedding φ := χ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hφ0 : φ 0 = x := hχ
  -- a ball in the chart without marks other than the centre
  have hO : IsOpen (φ ⁻¹' (ball x ρ \ (range ST1.targetMark \ {x}))) :=
    (isOpen_ball.sdiff ((finite_range _).subset sdiff_subset).isClosed).preimage hφ.continuous
  obtain ⟨R, hR, hRs⟩ := Metric.isOpen_iff.1 hO 0 (by
    simp only [mem_preimage, hφ0]; exact ⟨mem_ball_self hρ, fun h => h.2 rfl⟩)
  let r := R / 4
  have hr : 0 < r := by positivity
  have hsub : closedBall (0 : ℂ) (3 * r) ⊆ φ ⁻¹' (ball x ρ \ (range ST1.targetMark \ {x})) :=
    (closedBall_subset_ball (by simp only [r]; linarith)).trans hRs
  have hst : ∀ k, strip r k (-(3 / 2)) (3 / 2) ⊆ closedBall 0 (3 * r) := fun k w hw => by
    rw [mem_closedBall_zero_iff]; exact (strip_norm hr hw).2.le
  let u : Fin 4 → PortRegion := fun k =>
    (φ '' strip r k (-(3 / 2)) (3 / 2), φ '' strip r k (-(3 / 2)) (-(13 / 10)),
      φ '' strip r k (13 / 10) (3 / 2))
  refine ⟨u, φ '' ball 0 r, hφ.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hr, hφ0⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).1
  · intro k
    refine ⟨⟨hφ.isOpenMap _ (isOpen_strip _ _ _ _), (strip_connected hr k (by norm_num)).image _
      hφ.continuous.continuousOn, ?_, hφ.isOpenMap _ (isOpen_strip _ _ _ _),
      ((strip_connected hr k (by norm_num)).image _ hφ.continuous.continuousOn).nonempty, ?_,
      hφ.isOpenMap _ (isOpen_strip _ _ _ _),
      ((strip_connected hr k (by norm_num)).image _ hφ.continuous.continuousOn).nonempty, ?_⟩, ?_⟩
    · rintro i ⟨w, hw, hwi⟩
      refine (hsub (hst k hw)).2 ⟨⟨i, hwi.symm⟩, fun h => ?_⟩
      have : w = 0 := hφ.injective (h.trans hφ0.symm)
      have h2 := (strip_norm hr hw).1
      rw [this, norm_zero] at h2
      exact absurd h2 hr.le.not_gt
    · exact image_mono fun w hw => ⟨hw.1, hw.2.1.trans (by norm_num), hw.2.2⟩
    · exact image_mono fun w hw => ⟨lt_trans (by norm_num) hw.1, hw.2⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hsub (hst k hw)).1
  · intro c hc S hS hSV hSn
    by_contra hno
    push Not at hno
    have hlift : ∀ k, ∀ t : unitInterval, ∃ w ∈ strip r k (-(3 / 2)) (3 / 2), φ w = c k t :=
      fun k t => (hc k).2.2 (mem_range_self t)
    choose Q hQ1 hQ2 using hlift
    let P : Fin 4 → ℝ → ℂ := fun k t => Q k (projIcc 0 1 zero_le_one t)
    have hP : ∀ k, Continuous (P k) := fun k => by
      rw [hφ.isInducing.continuous_iff]
      have : φ ∘ P k = fun t => c k (projIcc 0 1 zero_le_one t) := funext fun t => hQ2 k _
      rw [this]
      exact (c k).continuous.comp continuous_projIcc
    obtain ⟨C, hCo, hC1, hC2, hC3⟩ := enclosed hr hP (fun k t => hQ1 k _)
      (fun k => by
        obtain ⟨w, hw, he⟩ := (hc k).1
        have : P k 0 = w := hφ.injective (by
          simp only [P, hQ2]; rw [he, projIcc_left]; rfl)
        rw [this]; exact hw.2.1.le)
      (fun k => by
        obtain ⟨w, hw, he⟩ := (hc k).2.1
        have : P k 1 = w := hφ.injective (by
          simp only [P, hQ2]; rw [he, projIcc_right]; rfl)
        rw [this]; exact hw.1.le)
    have hcomp : IsCompact (closure C) :=
      (isCompact_closedBall (0 : ℂ) (3 * r)).of_isClosed_subset isClosed_closure
        (closure_minimal hC2 isClosed_closedBall)
    have hcl : closure (φ '' C) ⊆ φ '' closure C :=
      closure_minimal (image_mono subset_closure) (hcomp.image hφ.continuous).isClosed
    refine hSn ((hS.subset_of_closure_inter_subset (hφ.isOpenMap _ hCo)
      (hSV.mono (inter_subset_inter_right _ (image_mono hC1))) ?_).trans ?_)
    · rintro y ⟨hy, hyS⟩
      obtain ⟨w, hw, rfl⟩ := hcl hy
      rcases hC3 w hw with h | ⟨k, t, -, rfl⟩
      · exact ⟨w, h, rfl⟩
      · exact absurd (hno k) (nonempty_iff_ne_empty.1 ⟨_, hyS, _, (hQ2 k _).symm⟩)
    · rintro _ ⟨w, hw, rfl⟩
      exact (hsub (hC2 hw)).1

/-- **The finite stock of corridors.** -/
theorem GapCorridor_of : P579.GapCorridor := by
  intro ε hε
  choose u V hVo hxV hVb hu hsep using fun x : ST1.Sphere => ring_at x (show 0 < ε / 8 by positivity)
  obtain ⟨T, hT⟩ := (isCompact_univ (X := ST1.Sphere)).elim_finite_subcover V hVo
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  refine ⟨ε / 4, by positivity, T.biUnion fun x => Finset.univ.image (u x), ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨x, -, k, rfl⟩ := hv
    exact (hu x k).1
  intro N F hN hF hNF
  refine ⟨(T.biUnion fun x => Finset.univ.image (u x)).filter
    fun v => ∀ x ∈ v.1, ∀ x' ∈ N ∪ F, ε / 4 ≤ dist x x', Finset.filter_subset _ _,
    fun v hv => (Finset.mem_filter.1 hv).2, ?_⟩
  rintro c hc S hS ⟨n, hnS, hnN⟩ ⟨f, hfS, hfF⟩
  -- a point of `S` at distance `ε/2` from `N`
  have hf : ε ≤ infDist f N := (le_infDist hN.nonempty).2 fun y hy => by
    rw [dist_comm]; exact hNF y hy f hfF
  obtain ⟨p, hpS, hp⟩ := hS.intermediate_value hnS hfS (continuous_infDist_pt N).continuousOn
    (show ε / 2 ∈ Icc (infDist n N) (infDist f N) by
      rw [infDist_zero_of_mem hnN]; exact ⟨by positivity, by linarith⟩)
  have hpN : ∀ y ∈ N, ε / 2 ≤ dist p y := fun y hy => hp ▸ infDist_le_dist_of_mem hy
  have hpF : ∀ y ∈ F, ε / 2 ≤ dist p y := fun y hy => by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm, hpm⟩ := (infDist_lt_iff hN.nonempty).1
      (show infDist p N < ε - dist p y by linarith)
    have h1 := hNF m hm y hy
    have h2 := dist_triangle_left m y p
    linarith
  obtain ⟨x, hxT, hpx⟩ : ∃ x ∈ T, p ∈ V x := by simpa using hT (mem_univ p)
  have hpx' : dist p x < ε / 8 := hVb x hpx
  have hL : ∀ k, u x k ∈ (T.biUnion fun x => Finset.univ.image (u x)).filter
      fun v => ∀ x ∈ v.1, ∀ x' ∈ N ∪ F, ε / 4 ≤ dist x x' := fun k => by
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x, hxT, Finset.mem_image_of_mem _
      (Finset.mem_univ k)⟩, fun z hz y hy => ?_⟩
    have h1 : dist z x < ε / 8 := (hu x k).2 hz
    have h2 : ε / 2 ≤ dist p y := hy.elim (hpN y) (hpF y)
    have h3 := dist_triangle p x y
    have h4 := dist_triangle_left x y z
    linarith
  obtain ⟨k, z, hzS, hz⟩ := hsep x (fun k => c (u x k)) (fun k => hc _ (hL k)) S hS ⟨p, hpS, hpx⟩
    fun h => by
      have h1 : dist f x < ε / 8 := h hfS
      have h2 := hpF f hfF
      have h3 := dist_triangle_right p f x
      linarith
  exact ⟨z, hzS, mem_iUnion₂.2 ⟨_, hL k, hz⟩⟩

end CriticalFK.P1485
