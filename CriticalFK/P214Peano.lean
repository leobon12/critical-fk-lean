import CriticalFK.S10DefsFans
import IGBlueprint.Lib.N51_2FinSfx
import IGBlueprint.Lib.N77_4StripRibbons
import MoT.S31T
import IGBlueprint.Lib.N17_2Window

/-! The rim of a domain with a null family of excursions is a locally connected compactum (property S), so only
finitely many components of its complement are large (`MoT.S31T.finite_large_comps`). No side theory of crosscuts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P214
open S10

attribute [local instance] Lib.CurveBorel.sphMetric

/-- `K` is a finite union of small connected closed pieces. -/
def PropS (K : Set Sph) : Prop := ∀ ε > 0, ∃ F : Set (Set Sph), F.Finite ∧ ⋃₀ F = K ∧
  ∀ A ∈ F, IsClosed A ∧ IsPreconnected A ∧ ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε

theorem exists_ball {x : Sph} {O : Set Sph} (hO : O ∈ 𝓝 x) : ∃ r > 0, sBall x r ⊆ O := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨r, hr, fun y (hy : sdist x y < r) => h ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact (Lib.CurveBorel.dist_le_sdist x y).trans_lt hy

theorem locallyConnected_of_propS {K : Set Sph} (h : PropS K) : LocallyConnectedSpace K := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x O hO
  obtain ⟨O', hO', hsub⟩ := mem_nhds_subtype K x O |>.1 hO
  obtain ⟨r, hr, hb⟩ := exists_ball hO'
  obtain ⟨F, hF, hU, hA⟩ := h (r / 2) (half_pos hr)
  let N : Set Sph := ⋃₀ {A ∈ F | (x : Sph) ∈ A}
  let M : Set Sph := ⋃₀ {A ∈ F | (x : Sph) ∉ A}
  have hN : IsPreconnected N := isPreconnected_sUnion (x : Sph) _ (fun A hA' => hA'.2) fun A hA' => (hA A hA'.1).2.1
  have hNK : N ⊆ K := fun y ⟨A, hA', hy⟩ => hU ▸ ⟨A, hA'.1, hy⟩
  have hM : IsClosed M := (hF.subset fun A hA' => hA'.1).isClosed_sUnion fun A hA' => (hA A hA'.1).1
  refine ⟨Subtype.val ⁻¹' N, ?_, ?_, ?_⟩
  · refine mem_nhds_subtype K x _ |>.2 ⟨Mᶜ, hM.isOpen_compl.mem_nhds ?_, fun y hy => ?_⟩
    · rintro ⟨A, hA', hx⟩; exact hA'.2 hx
    · obtain ⟨A, hA', hyA⟩ : (y : Sph) ∈ ⋃₀ F := hU ▸ y.2
      by_cases hx : (x : Sph) ∈ A
      · exact ⟨A, ⟨hA', hx⟩, hyA⟩
      · exact absurd ⟨A, ⟨hA', hx⟩, hyA⟩ hy
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hNK]
  · rintro y ⟨A, hA', hy⟩
    refine hsub (hb ?_)
    show sdist (x : Sph) y < r
    exact ((hA A hA'.1).2.2 _ hA'.2 _ hy).trans_lt (half_lt_self hr)

/-- A curve is a finite union of small pieces. -/
theorem curve_pieces {g : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set (Set Sph), F.Finite ∧ ⋃₀ F = g '' Icc 0 1 ∧
      ∀ A ∈ F, IsClosed A ∧ IsPreconnected A ∧ ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : 0 < (n : ℝ) := (by positivity : (0 : ℝ) < 1 / δ).trans hn
  let I : ℕ → Set ℝ := fun k => Icc (k / n : ℝ) ((k + 1) / n) ∩ Icc 0 1
  have hI : ∀ k, IsPreconnected (I k) := fun k => by
    show IsPreconnected (Icc _ _ ∩ Icc _ _); rw [Icc_inter_Icc]; exact isPreconnected_Icc
  have hIc : ∀ k, IsCompact (I k) := fun k => isCompact_Icc.inter_right isClosed_Icc
  refine ⟨(fun k => g '' I k) '' Iio (n + 1), (finite_Iio _).image _, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨k, -, rfl⟩, t, ht, rfl⟩; exact ⟨t, ht.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have h1 : 0 ≤ t * n := mul_nonneg ht.1 hn0.le
      refine ⟨_, ⟨⌊t * n⌋₊, ?_, rfl⟩, t, ⟨⟨?_, ?_⟩, ht⟩, rfl⟩
      · refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
        nlinarith [ht.2]
      · rw [div_le_iff₀ hn0]; exact Nat.floor_le h1
      · rw [le_div_iff₀ hn0]; exact (Nat.lt_floor_add_one _).le
  · rintro _ ⟨k, -, rfl⟩
    have hc := hg.mono (inter_subset_right : I k ⊆ Icc 0 1)
    refine ⟨((hIc k).image_of_continuousOn hc).isClosed, (hI k).image _ hc, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h1 : dist s t < δ := by
      have h2 : |s - t| ≤ 1 / n := by
        have e : ((k : ℝ) + 1) / n = k / n + 1 / n := by ring
        rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
      rw [Real.dist_eq]
      refine h2.trans_lt ?_
      rw [div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hδ] at hn
      linarith
    have h3 := hu s hs.2 t ht.2 h1
    refine (Lib.CurveBorel.sdist_le_dist _ _).trans ?_
    have h4 : Real.pi / 2 * dist (g s) (g t) ≤ 2 * dist (g s) (g t) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) dist_nonneg
    linarith

theorem closure_small {A : Set Sph} {ε : ℝ} (h : ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε) :
    ∀ x ∈ closure A, ∀ y ∈ closure A, sdist x y ≤ ε := by
  have hc : ∀ x : Sph, Continuous (sdist x) := fun x => Lib.N15_1.continuous_sdist x
  have h1 : ∀ x ∈ A, ∀ y ∈ closure A, sdist x y ≤ ε := fun x hx =>
    closure_minimal (fun y hy => h x hx y hy) (isClosed_le (hc x) continuous_const)
  intro x hx y hy
  rw [Lib.CurveBorel.sdist_comm]
  refine closure_minimal (fun z hz => ?_) (isClosed_le (hc y) continuous_const) hx
  show sdist y z ≤ ε
  rw [Lib.CurveBorel.sdist_comm]; exact h1 z hz y hy

/-- **A curve with a null family of curves attached to it has property S.** -/
theorem propS_attached {g : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1)) {E : Set Curve}
    (hs : ∀ a ∈ E, a.start ∈ g '' Icc 0 1)
    (hn : ∀ ε > 0, {T : Region | ∃ a ∈ E, T = a.trace ∧ ε ≤ sDiam T}.Finite) :
    PropS (closure (g '' Icc 0 1 ∪ ⋃ a ∈ E, a.trace)) := by
  intro ε hε
  have hrun : ∀ a : Curve, ContinuousOn a.run (Icc 0 1) := fun a => (Lib.N17_2Window.continuous_run a).continuousOn
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨F, hF, hFU, hFA⟩ := curve_pieces hg h3
  set Λ := {T : Region | ∃ a ∈ E, T = a.trace ∧ ε / 3 ≤ sDiam T} with hΛ
  have hΛf : Λ.Finite := hn _ h3
  -- the pieces of the large curves
  have hbig : ∀ T : Region, ∃ G : Set (Set Sph), G.Finite ∧ (T ∈ Λ → ⋃₀ G = T) ∧
      ∀ A ∈ G, IsClosed A ∧ IsPreconnected A ∧ ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε / 3 := by
    intro T
    by_cases hT : T ∈ Λ
    · obtain ⟨a, -, rfl, -⟩ := hT
      obtain ⟨G, h1, h2, h3⟩ := curve_pieces (hrun a) h3
      exact ⟨G, h1, fun _ => h2, h3⟩
    · exact ⟨∅, finite_empty, fun h => absurd h hT, by simp⟩
  choose G hG hGU hGA using hbig
  -- the small curves, attached to the pieces of `g`
  let att : Set Sph → Set Sph := fun A => A ∪ ⋃ a ∈ {a ∈ E | a.trace ∉ Λ ∧ a.start ∈ A}, a.trace
  have hst : ∀ a : Curve, a.start ∈ a.trace := fun a => ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsmall : ∀ a ∈ E, a.trace ∉ Λ → ∀ x ∈ a.trace, ∀ y ∈ a.trace, sdist x y ≤ ε / 3 := fun a ha hl x hx y hy => by
    by_contra hc
    exact hl ⟨a, ha, rfl, (not_le.1 hc).le.trans (Lib.N51_2Fin.le_diam hx hy)⟩
  refine ⟨(fun A => closure (att A)) '' F ∪ ⋃ T ∈ Λ, G T, (hF.image _).union (hΛf.biUnion fun T _ => hG T), ?_, ?_⟩
  · have hcl : ⋃₀ ((fun A => closure (att A)) '' F ∪ ⋃ T ∈ Λ, G T) =
        closure (⋃₀ F ∪ ⋃ a ∈ E, a.trace) := by
      refine Subset.antisymm (sUnion_subset ?_) (closure_minimal (union_subset ?_ ?_) ?_)
      · rintro B (⟨A, hA, rfl⟩ | hB)
        · refine closure_mono (union_subset ?_ ?_)
          · exact (subset_sUnion_of_mem hA).trans subset_union_left
          · refine iUnion₂_subset fun a ha => ?_
            exact (subset_biUnion_of_mem (u := fun a : Curve => a.trace) ha.1).trans subset_union_right
        · obtain ⟨T, hT, hB⟩ := mem_iUnion₂.1 hB
          obtain ⟨a, ha, he, -⟩ := id hT
          have h1 : B ⊆ a.trace := by rw [← he, ← hGU T hT]; exact subset_sUnion_of_mem hB
          exact h1.trans (((subset_biUnion_of_mem (u := fun a : Curve => a.trace) ha).trans
            subset_union_right).trans subset_closure)
      · refine sUnion_subset fun A hA => ?_
        exact (subset_union_left.trans subset_closure).trans
          (subset_sUnion_of_mem (Or.inl ⟨A, hA, rfl⟩))
      · refine iUnion₂_subset fun a ha => ?_
        by_cases hl : a.trace ∈ Λ
        · intro x hx
          rw [← hGU _ hl] at hx
          obtain ⟨B, hB, hx⟩ := hx
          exact ⟨B, Or.inr (mem_iUnion₂.2 ⟨_, hl, hB⟩), hx⟩
        · obtain ⟨A, hA, hsA⟩ : a.start ∈ ⋃₀ F := hFU ▸ hs a ha
          refine Subset.trans ?_ (subset_sUnion_of_mem (Or.inl ⟨A, hA, rfl⟩))
          exact ((subset_biUnion_of_mem (u := fun a : Curve => a.trace)
            (show a ∈ {a ∈ E | a.trace ∉ Λ ∧ a.start ∈ A} from ⟨ha, hl, hsA⟩)).trans
            subset_union_right).trans subset_closure
      · refine ((hF.image _).union (hΛf.biUnion fun T _ => hG T)).isClosed_sUnion ?_
        rintro B (⟨A, hA, rfl⟩ | hB)
        · exact isClosed_closure
        · obtain ⟨T, hT, hB⟩ := mem_iUnion₂.1 hB
          exact (hGA T B hB).1
    rw [hcl, hFU]
  · rintro B (⟨A, hA, rfl⟩ | hB)
    · obtain ⟨-, h2, h4⟩ := hFA A hA
      refine ⟨isClosed_closure, IsPreconnected.closure ?_, closure_small ?_⟩
      · rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
        · have : att ∅ = ∅ := by simp [att]
          rw [this]; exact isPreconnected_empty
        refine isPreconnected_of_forall p fun y hy => ?_
        rcases hy with hy | hy
        · exact ⟨A, subset_union_left, hp, hy, h2⟩
        · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
          refine ⟨A ∪ a.trace, union_subset subset_union_left ?_, Or.inl hp, Or.inr hy, ?_⟩
          · exact (subset_biUnion_of_mem (u := fun a : Curve => a.trace) ha).trans subset_union_right
          · exact h2.union a.start ha.2.2 (hst a) (isPreconnected_Icc.image _ (hrun a))
      · -- every point is near a point of the piece
        have near : ∀ x ∈ att A, ∃ p ∈ A, sdist x p ≤ ε / 3 := by
          rintro x (hx | hx)
          · exact ⟨x, hx, by rw [Lib.CurveBorel.sdist_self]; exact h3.le⟩
          · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
            exact ⟨a.start, ha.2.2, hsmall a ha.1 ha.2.1 x hx _ (hst a)⟩
        intro x hx y hy
        obtain ⟨p, hp, h5⟩ := near x hx
        obtain ⟨q, hq, h6⟩ := near y hy
        have h7 := h4 p hp q hq
        have h8 := Lib.CurveBorel.sdist_triangle x p y
        have h9 := Lib.CurveBorel.sdist_triangle p q y
        rw [Lib.CurveBorel.sdist_comm q y] at h9
        linarith
    · obtain ⟨T, hT, hB⟩ := mem_iUnion₂.1 hB
      obtain ⟨h5, h6, h7⟩ := hGA T B hB
      exact ⟨h5, h6, fun x hx y hy => (h7 x hx y hy).trans (by linarith)⟩

end CriticalFK.P214
