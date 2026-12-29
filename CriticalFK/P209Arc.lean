import CriticalFK.P209Loops

/-! P209: a simple arc inside a simple loop is open in the loop at its interior points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10

theorem image_contains {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc (c - δ) (c + δ))) (hi : InjOn f (Icc (c - δ) (c + δ))) :
    ∃ lo hi, lo < f c ∧ f c < hi ∧ Ioo lo hi ⊆ f '' Icc (c - δ) (c + δ) := by
  have hle : c - δ ≤ c + δ := by linarith
  have h1 : c - δ ∈ Icc (c - δ) (c + δ) := left_mem_Icc.2 hle
  have h2 : c + δ ∈ Icc (c - δ) (c + δ) := right_mem_Icc.2 hle
  have h3 : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  rcases hf.strictMonoOn_of_injOn_Icc' hle hi with h | h
  · exact ⟨_, _, h h1 h3 (by linarith), h h3 h2 (by linarith),
      Ioo_subset_Icc_self.trans (intermediate_value_Icc hle hf)⟩
  · exact ⟨_, _, h h3 h2 (by linarith), h h1 h3 (by linarith),
      Ioo_subset_Icc_self.trans (intermediate_value_Icc' hle hf)⟩

theorem run_continuousOn (a : Curve) : ContinuousOn a.run unitInterval := by
  rw [continuousOn_iff_continuous_restrict]
  refine (map_continuous a.rep).congr fun t => ?_
  show _ = a.run t
  rw [Curve.run, dif_pos t.2]

theorem arc_open {L : ST3.Loop} (hL : L.IsSimple) {a : Curve} (ha : a.Simple)
    (h : a.openTrace ⊆ L.trace) :
    ∃ O : Set Sph, IsOpen O ∧ a.run (1 / 2) ∈ O ∧ L.trace ∩ O ⊆ a.openTrace := by
  obtain ⟨η, rfl, hη⟩ := hL
  rw [ST3.trace_loopOf] at h ⊢
  let e : ST3.LoopCircle ≃ₜ range η :=
    (η.continuous.isClosedEmbedding hη).isEmbedding.toHomeomorph
  have he : ∀ x, (e x : Sph) = η x := fun x => rfl
  let I : Set ℝ := Icc (1 / 4) (3 / 4)
  have hI : I ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ t ∈ I, a.run t ∈ range η := fun t ht => h ⟨t, hI ht, rfl⟩
  classical
  let x₀ : ST3.LoopCircle := e.symm ⟨a.run (1 / 2), hmem _ (by constructor <;> norm_num)⟩
  let g : ℝ → ST3.LoopCircle := fun t => if ht : t ∈ I then e.symm ⟨a.run t, hmem t ht⟩ else x₀
  have hηg : ∀ t ∈ I, η (g t) = a.run t := fun t ht => by
    show η (dite _ _ _) = _
    rw [dif_pos ht, ← he, e.apply_symm_apply]
  have hgc : ContinuousOn g I := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun t : I => (⟨a.run t, hmem t t.2⟩ : range η) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1
        ((run_continuousOn a).mono fun t ht => Ioo_subset_Icc_self (hI ht))) _
    refine (e.symm.continuous.comp h1).congr fun t => ?_
    show _ = dite _ _ _
    rw [dif_pos t.2]; rfl
  have hgi : InjOn g I := fun s hs t ht hst => by
    refine ha (Ioo_subset_Icc_self (hI hs)) (Ioo_subset_Icc_self (hI ht)) ?_
    rw [← hηg s hs, ← hηg t ht, hst]
  have hhalf : (1 / 2 : ℝ) ∈ I := by constructor <;> norm_num
  obtain ⟨u₀, hu₀⟩ : ∃ u : ℝ, (u : AddCircle (1 : ℝ)) = g (1 / 2) := QuotientAddGroup.mk_surjective _
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let κ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (u₀ - 1 / 2)
  have hus : u₀ ∈ κ.source := by
    show u₀ ∈ Ioo (u₀ - 1 / 2) (u₀ - 1 / 2 + 1); constructor <;> linarith
  have hgt : g (1 / 2) ∈ κ.target := hu₀ ▸ κ.map_source hus
  have hκ : κ.symm (g (1 / 2)) = u₀ := by rw [← hu₀]; exact κ.left_inv hus
  have hnhds : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), g t ∈ κ.target := by
    have h1 : I ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    exact (hgc.continuousAt h1).eventually (κ.open_target.mem_nhds hgt)
  obtain ⟨δ', hδ', hδt⟩ := Metric.eventually_nhds_iff.1 hnhds
  let δ := min (δ' / 2) (1 / 4)
  have hδ : 0 < δ := by positivity
  have hJ : Icc (1 / 2 - δ) (1 / 2 + δ) ⊆ I := fun t ht => by
    have := min_le_right (δ' / 2) (1 / 4)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJt : ∀ t ∈ Icc (1 / 2 - δ) (1 / 2 + δ), g t ∈ κ.target := fun t ht => by
    have h1 := min_le_left (δ' / 2) (1 / 4)
    refine hδt ?_
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨lo, hi, h1, h2, h3⟩ := image_contains (f := fun t => κ.symm (g t)) (c := 1 / 2) hδ
    (κ.continuousOn_symm.comp (hgc.mono hJ) hJt)
    (κ.symm.injOn.comp (hgi.mono hJ) hJt)
  have hO₀ : IsOpen (κ.target ∩ κ.symm ⁻¹' Ioo lo hi) :=
    κ.symm.isOpen_inter_preimage isOpen_Ioo
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpenMap _ hO₀)
  refine ⟨O, hO, ?_, ?_⟩
  · have h4 : e (g (1 / 2)) ∈ Subtype.val ⁻¹' O := by
      rw [hOe]; exact mem_image_of_mem _ ⟨hgt, h1, h2⟩
    have h5 : (e (g (1 / 2)) : Sph) = a.run (1 / 2) := by rw [he, hηg _ hhalf]
    rw [← h5]; exact h4
  · rintro _ ⟨⟨x, rfl⟩, hxO⟩
    have h4 : e x ∈ e '' (κ.target ∩ κ.symm ⁻¹' Ioo lo hi) := by rw [← hOe]; exact hxO
    obtain ⟨y, ⟨hyt, hy⟩, hxy⟩ := h4
    obtain rfl := e.injective hxy
    obtain ⟨t, ht, hte⟩ := h3 hy
    have h5 : g t = y := κ.symm.injOn (hJt t ht) hyt hte
    exact ⟨t, hI (hJ ht), by rw [← h5, hηg t (hJ ht)]⟩

end CriticalFK.P209
