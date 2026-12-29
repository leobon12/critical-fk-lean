import CriticalFK.P491TreeMono

/-! Change of the root chart for observations at arbitrary deeper nodes. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma sphere_inter_near {K : Set ST3.Sphere} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closedDisc, ∀ y ∈ K, dist x y < δ →
      ∃ z ∈ K ∩ closedDisc, dist x z < ε := by
  let U := ⋃ z ∈ K ∩ closedDisc, ball z ε
  have hU : IsOpen U := isOpen_biUnion fun z _ => isOpen_ball
  have hdis : Disjoint (closedDisc \ U) K := by
    rw [disjoint_left]
    intro x hx hxK
    exact hx.2 (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨⟨hxK, hx.1⟩, mem_ball_self hε⟩⟩)
  have hC : IsCompact (closedDisc \ U) :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).diff hU
  obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist hC hK.isClosed hdis
  refine ⟨(δ : ℝ), hδ, fun x hx y hy hxy => ?_⟩
  have hxU : x ∈ U := by
    by_contra hn
    have hd' : (δ : ℝ) < dist x y := by
      have hh := (ENNReal.toReal_lt_toReal (by simp) (edist_ne_top x y)).2
        (hd x ⟨hx, hn⟩ y hy)
      simpa [edist_dist] using hh
    exact (not_lt_of_ge hd'.le) hxy
  obtain ⟨z, hzx⟩ := mem_iUnion.1 hxU
  obtain ⟨hz, hzx⟩ := mem_iUnion.1 hzx
  exact ⟨z, hz, hzx⟩

lemma spatial_chart (φ : S07.ClosureMap) (hφ : MapsTo (ext φ) (closedBall 0 1) (closedBall 0 1))
    {view : ℂ → ℂ} (hv : IsCompact (view '' closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedDisc, ∀ w ∈ closedDisc,
      dist (plane z) (ext φ (plane w)) < δ →
      (∃ u ∈ closedBall (0 : ℂ) 1, dist w (OnePoint.some (view u)) < δ) →
      ∃ u ∈ closedBall (0 : ℂ) 1, dist z (OnePoint.some (ext φ (view u))) < ε := by
  obtain ⟨η, hη, hu⟩ := uniform_chart φ (half_pos hε)
  obtain ⟨κ, hκ, hk⟩ := sphere_inter_near (hv.image OnePoint.continuous_coe) hη
  obtain ⟨τ, hτ, ht⟩ := uniform_some (half_pos hε)
  refine ⟨min κ τ, lt_min hκ hτ, fun z hz w hw hd ⟨u, hU, hwu⟩ => ?_⟩
  obtain ⟨v, ⟨⟨v', ⟨u', hu', huv⟩, hv'⟩, hvD⟩, hwv⟩ :=
    hk w hw (OnePoint.some (view u)) ⟨view u, ⟨u, hU, rfl⟩, rfl⟩
      (hwu.trans_le (min_le_left _ _))
  subst v'
  subst v
  have h1 := ht (plane z) (plane_mem hz) (ext φ (plane w)) (hφ (plane_mem hw))
    (hd.trans_le (min_le_right _ _))
  rw [coe_plane hz] at h1
  have h2 := hu w hw (OnePoint.some (view u')) hvD hwv
  refine ⟨u', hu', (dist_triangle _ (OnePoint.some (ext φ (plane w))) _).trans_lt ?_⟩
  change dist (OnePoint.some (ext φ (plane w)) : ST3.Sphere)
    (OnePoint.some (ext φ (view u'))) < ε / 2 at h2
  exact add_lt_add h1 h2 |>.trans_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

/-- Each closure map takes compact sets to compact sets, including sets which meet its
zero extension. This is the only hypothesis used about the deeper charts. -/
lemma tree_chart (φ : S07.ClosureMap) (hφ : MapsTo (ext φ) (closedBall 0 1) (closedBall 0 1)) :
    ∀ d (ω : Ω) (view : ℂ → ℂ), (∀ K, IsCompact K → IsCompact (view '' K)) →
    ∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧
      ∀ (x : FDisk) (cell cell' : S03.DiskDart x.1.2 → Set ST3.Sphere),
        (∀ a, cell a ⊆ closedDisc) → (∀ a, cell' a ⊆ closedDisc) →
        (∀ a, ∀ z ∈ cell' a, ∃ w ∈ cell a, dist (plane z) (ext φ (plane w)) < δ) →
        TreeNear T δ d x cell ω view → TreeNear T ε d x cell' ω (ext φ ∘ view) := by
  intro d
  induction d with
  | zero =>
    intro ω view hv ε hε
    obtain ⟨η, hη, hs⟩ := spatial_chart φ hφ (hv _ (isCompact_closedBall _ _)) hε
    refine ⟨min η ε, lt_min hη hε, min_le_right _ _, fun x C C' hC hC' hh H => ?_⟩
    refine ⟨H.1.trans_le (min_le_right _ _), fun a z hz => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hh a z hz
    exact hs z (hC' a hz) w (hC a hw) (hzw.trans_le (min_le_left _ _))
      ((H.2 a w hw).imp fun u hu => ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩)
  | succ d ih =>
    intro ω view hv ε hε
    by_cases hf : {n | ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter}.Finite
    · obtain ⟨η, hη, hs⟩ := spatial_chart φ hφ (hv _ (isCompact_closedBall _ _)) hε
      let A := {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter}
      have : Finite A := hf.to_subtype
      have hc : ∀ j : A, ∃ δ > 0, δ ≤ ε ∧
          ∀ (x : FDisk) (cell cell' : S03.DiskDart x.1.2 → Set ST3.Sphere),
            (∀ a, cell a ⊆ closedDisc) → (∀ a, cell' a ⊆ closedDisc) →
            (∀ a, ∀ z ∈ cell' a, ∃ w ∈ cell a, dist (plane z) (ext φ (plane w)) < δ) →
            TreeNear T δ d x cell (T.shift j.val ω) (view ∘ T.map ω j.val) →
            TreeNear T ε d x cell' (T.shift j.val ω) (ext φ ∘ (view ∘ T.map ω j.val)) := by
        intro j
        exact ih _ _ (fun K hK => by
          rw [Set.image_comp]
          exact hv _ (ext_image_compact _ hK)) ε hε
      choose r hr hre hrec using hc
      have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ min η ε ∧ ∀ j : A, δ ≤ r j := by
        have he₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ min η ε :=
          mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (lt_min hη hε))
        have he₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j : A, δ ≤ r j :=
          Filter.eventually_all.mpr fun j => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hr j))
        exact he₁.and he₂
      obtain ⟨δ, ⟨hδm, hδr⟩, hδ⟩ := (he.and self_mem_nhdsWithin).exists
      have hδε := hδm.trans (min_le_right _ _)
      have hδη := hδm.trans (min_le_left _ _)
      refine ⟨δ, hδ, hδε, fun x C C' hC hC' hh H => ?_⟩
      obtain ⟨⟨h1, h2⟩, b, w, l, h3, h4, m, h5, h6, h7, h8⟩ := H
      refine ⟨⟨h1.trans_le hδε, fun a z hz => ?_⟩, b, w, l, h3, path_mono hδε h4, ?_⟩
      · obtain ⟨w, hw, hzw⟩ := hh a z hz
        exact hs z (hC' a hz) w (hC a hw) (hzw.trans_le hδη)
          ((h2 a w hw).imp fun u hu => ⟨hu.1, hu.2.trans_le hδη⟩)
      · let g : A → {n : ℕ // ∃ c, T.piece ω n = some c ∧ δ ≤ c.perimeter} :=
          fun j => ⟨j.1, j.2.imp fun c hc => ⟨hc.1, hδε.trans hc.2⟩⟩
        refine ⟨fun j => m (g j), fun j k h => Subtype.ext (by
            have hh := congrArg Subtype.val (h5 h); exact hh),
          fun j c hc => ?_, fun i p hp hi => ?_, fun j => ?_⟩
        · obtain ⟨a, ha, hn⟩ := h6 (g j) c hc
          exact ⟨a, ha, jump_mono hδε hn⟩
        · by_cases hex : ∃ j, m j = i
          · obtain ⟨j, hj⟩ := hex
            obtain ⟨c, hc, hce⟩ := j.property
            have hlt : c.perimeter < ε := by
              by_contra hle
              exact hi ⟨j.1, c, hc, not_lt.1 hle⟩ hj
            obtain ⟨p', hp', hr, _⟩ := h8 j
            rw [hj, hp] at hp'
            obtain rfl := Option.some.inj hp'
            have hbound := (abs_lt.1 (hr c hc)).2
            linarith
          · push Not at hex
            exact (h7 i p hp hex).trans_le (by linarith)
        · obtain ⟨p, hp, hpε, hn⟩ := h8 (g j)
          refine ⟨p, hp, fun c hc => (hpε c hc).trans_le hδε, ?_⟩
          exact hrec j _ _ _ (fun a => hC (p.dart a)) (fun a => hC' (p.dart a))
            (fun a z hz => (hh (p.dart a) z hz).imp fun w hw => ⟨hw.1, hw.2.trans_le (hδr j)⟩)
            (tree_mono (hδr j) d _ _ _ _ hn)
    · refine ⟨ε, hε, le_rfl, fun x C C' hC hC' hh H => False.elim (hf ?_)⟩
      exact tree_large_finite H

end CriticalFK.P491
