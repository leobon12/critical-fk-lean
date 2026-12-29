import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Basic

/-! Step 3 of `FreeStrands`: components of compact sets, and why a far end of a strand reaches the edge of every box. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace CriticalFK.P301

/-- A component of a compact set which misses a closed set is separated from it by a clopen piece. -/
theorem exists_split {K B : Set ℂ} (hK : IsCompact K) (hB : IsClosed B) {w : ℂ} (hw : w ∈ K)
    (h : connectedComponentIn K w ∩ B = ∅) :
    ∃ K₁ ⊆ K, IsCompact K₁ ∧ IsCompact (K \ K₁) ∧ w ∈ K₁ ∧ K₁ ∩ B = ∅ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let x : K := ⟨w, hw⟩
  have hcomp : connectedComponentIn K w = Subtype.val '' connectedComponent x :=
    connectedComponentIn_eq_image hw
  let BK : Set K := Subtype.val ⁻¹' B
  have hBK : IsCompact BK := (hB.preimage continuous_subtype_val).isCompact
  have hdis : Disjoint BK (⋂ s : { s : Set K // IsClopen s ∧ x ∈ s }, (s : Set K)) := by
    rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
    intro y hy hyc
    have : (y : ℂ) ∈ connectedComponentIn K w ∩ B := ⟨hcomp ▸ ⟨y, hyc, rfl⟩, hy⟩
    rw [h] at this
    exact this
  have hdir : Directed (· ⊇ ·) fun s : { s : Set K // IsClopen s ∧ x ∈ s } => (s : Set K) := by
    rintro ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩
    exact ⟨⟨s ∩ t, hs.inter ht, hxs, hxt⟩, inter_subset_left, inter_subset_right⟩
  have : Nonempty { s : Set K // IsClopen s ∧ x ∈ s } := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨s, hs, hxs⟩, hsB⟩ := hBK.elim_directed_family_closed
    (fun s : { s : Set K // IsClopen s ∧ x ∈ s } => (s : Set K)) (fun s => s.2.1.1) hdis hdir
  have hdiff : K \ Subtype.val '' s = Subtype.val '' sᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, fun hh => hy' ⟨_, hh, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨y', hy', he⟩
      exact hy (Subtype.ext he ▸ hy')
  refine ⟨Subtype.val '' s, ?_, hs.1.isCompact.image continuous_subtype_val, ?_, ⟨x, hxs, rfl⟩, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · rw [hdiff]; exact hs.2.isClosed_compl.isCompact.image continuous_subtype_val
  · ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨y, hy, rfl⟩ hyB
    exact disjoint_left.1 hsB (show y ∈ BK from hyB) hy

/-- The part of `K` whose components meet `B`. -/
def joined (K B : Set ℂ) : Set ℂ := {w ∈ K | (connectedComponentIn K w ∩ B).Nonempty}

theorem isClosed_joined {K B : Set ℂ} (hK : IsCompact K) (hB : IsClosed B) :
    IsClosed (joined K B) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  by_cases hwK : w ∈ K
  · have h : connectedComponentIn K w ∩ B = ∅ := by
      by_contra h
      exact hw ⟨hwK, nonempty_iff_ne_empty.2 h⟩
    obtain ⟨K₁, hK₁, hc₁, hc₂, hwK₁, hd⟩ := exists_split hK hB hwK h
    filter_upwards [hc₂.isClosed.isOpen_compl.mem_nhds (show w ∈ (K \ K₁)ᶜ from fun h => h.2 hwK₁)]
      with y hy hyj
    have hyK₁ : y ∈ K₁ := by
      by_contra hn
      exact hy ⟨hyj.1, hn⟩
    -- the component of `y` stays in `K₁`
    have hsub : connectedComponentIn K y ⊆ K₁ := by
      have hpre : IsPreconnected (connectedComponentIn K y) := isPreconnected_connectedComponentIn
      have hcov : connectedComponentIn K y ⊆ (K \ K₁)ᶜ ∪ K₁ᶜ := by
        intro u _
        by_cases hu : u ∈ K₁
        · exact Or.inl fun h => h.2 hu
        · exact Or.inr hu
      by_contra hns
      obtain ⟨u, hu, huK₁⟩ := not_subset.1 hns
      have hK₁c : IsClosed K₁ := hc₁.isClosed
      obtain ⟨t, ht, h1, h2⟩ := hpre _ _ hc₂.isClosed.isOpen_compl hK₁c.isOpen_compl hcov
        ⟨y, mem_connectedComponentIn hyj.1, fun h => h.2 hyK₁⟩ ⟨u, hu, huK₁⟩
      exact h1 ⟨connectedComponentIn_subset _ _ ht, h2⟩
    obtain ⟨u, hu, huB⟩ := hyj.2
    have : u ∈ K₁ ∩ B := ⟨hsub hu, huB⟩
    rw [hd] at this
    exact this
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hwK] with y hy hyj using hy hyj.1

theorem joined_joins {K B : Set ℂ} {w : ℂ} (hw : w ∈ joined K B) :
    ∃ y ∈ joined K B, y ∈ B ∧ y ∈ connectedComponentIn (joined K B) w := by
  obtain ⟨hwK, y, hy, hyB⟩ := hw
  have hsub : connectedComponentIn K w ⊆ joined K B := by
    intro u hu
    refine ⟨connectedComponentIn_subset _ _ hu, ?_⟩
    rw [← connectedComponentIn_eq hu]
    exact ⟨y, hy, hyB⟩
  exact ⟨y, hsub hy, hyB, isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hwK) hsub hy⟩

theorem mem_joined {K B C : Set ℂ} (hC : IsPreconnected C) (hCK : C ⊆ K) {w y : ℂ} (hw : w ∈ C)
    (hy : y ∈ C) (hyB : y ∈ B) : w ∈ joined K B :=
  ⟨hCK hw, y, hC.subset_connectedComponentIn hw hCK hy, hyB⟩

/-- **A far end reaches the edge of the box.** `D` is the connected target of the far end: the inner disk or the outside of
the annulus. -/
theorem reaches_edge {S B D : Set ℂ} {G : ℂ → ℂ} {g : ℂ → ℝ} {w : ℂ} (hSo : IsOpen S)
    (hG : DifferentiableOn ℂ G S) (hGi : InjOn G S) (hg : ContinuousOn g S) (hg1 : ∀ u ∈ S, g u ≤ 1)
    (hB : IsCompact B) (hBS : B ⊆ S) (hw : w ∈ interior B) (hw1 : g w = 1)
    (hD : IsPreconnected D) (hwD : G w ∈ D) (hDB : ¬ D ⊆ G '' B)
    (hfr : ∀ u ∈ S, 1 / 2 < g u → g u < 1 → G u ∉ D) :
    (connectedComponentIn (B ∩ {u | g u = 1}) w ∩ frontier B).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hwB : w ∈ B := interior_subset hw
  have hK : IsCompact (B ∩ {u | g u = 1}) := by
    have : B ∩ {u | g u = 1} = B ∩ g ⁻¹' {1} := rfl
    rw [this]
    exact hB.of_isClosed_subset ((hg.mono hBS).preimage_isClosed_of_isClosed hB.isClosed
      isClosed_singleton) inter_subset_left
  obtain ⟨K₁, hK₁, hc₁, hc₂, hwK₁, hd⟩ :=
    exists_split hK isClosed_frontier (show w ∈ B ∩ {u | g u = 1} from ⟨hwB, hw1⟩) hne
  have hK₁i : K₁ ⊆ interior B := by
    intro u hu
    by_contra hui
    have : u ∈ K₁ ∩ frontier B := ⟨hu, subset_closure (hK₁ hu).1, hui⟩
    rw [hd] at this
    exact this
  -- the open set around `K₁`
  have hO : IsOpen (S ∩ g ⁻¹' Ioi (1 / 2)) := hg.isOpen_inter_preimage hSo isOpen_Ioi
  have hW : IsOpen (interior B ∩ (S ∩ g ⁻¹' Ioi (1 / 2)) ∩ ((B ∩ {u | g u = 1}) \ K₁)ᶜ) :=
    (isOpen_interior.inter hO).inter hc₂.isClosed.isOpen_compl
  have hKW : K₁ ⊆ interior B ∩ (S ∩ g ⁻¹' Ioi (1 / 2)) ∩ ((B ∩ {u | g u = 1}) \ K₁)ᶜ := by
    intro u hu
    refine ⟨⟨hK₁i hu, hBS (hK₁ hu).1, ?_⟩, fun h => h.2 hu⟩
    have : g u = 1 := (hK₁ hu).2
    show 1 / 2 < g u
    rw [this]; norm_num
  obtain ⟨U, hUo, hKU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure hc₁ hW hKW
  have hUS : closure U ⊆ S := fun u hu => (hUW hu).1.2.1
  have hUB : closure U ⊆ B := fun u hu => interior_subset (hUW hu).1.1
  have hUS' : U ⊆ S := subset_closure.trans hUS
  -- the image is open
  have hGU : IsOpen (G '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have han : AnalyticAt ℂ G u := hG.analyticAt (hSo.mem_nhds (hUS' hu))
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h1 : ∀ᶠ u' in 𝓝[≠] u, u' ∈ S ∧ G u' = G u :=
        ((hSo.eventually_mem (hUS' hu)).and h).filter_mono nhdsWithin_le_nhds
      obtain ⟨u', ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
      exact h4 (hGi h2 (hUS' hu) h3)
    · exact h (image_mem_map (hUo.mem_nhds hu))
  have hcl : closure (G '' U) ⊆ G '' closure U :=
    closure_minimal (image_mono subset_closure)
      (hUc.image_of_continuousOn (hG.continuousOn.mono hUS)).isClosed
  have hDU : D ⊆ G '' U := by
    have hcov : D ⊆ G '' U ∪ (closure (G '' U))ᶜ := by
      intro d hd
      by_cases h : d ∈ closure (G '' U)
      · left
        obtain ⟨u, hu, rfl⟩ := hcl h
        by_cases huU : u ∈ U
        · exact ⟨u, huU, rfl⟩
        · exfalso
          have h1 := hUW hu
          have h2 : g u ≠ 1 := by
            intro h2
            by_cases h3 : u ∈ K₁
            · exact huU (hKU h3)
            · exact h1.2 ⟨⟨hUB hu, h2⟩, h3⟩
          exact hfr u (hUS hu) h1.1.2.2 (lt_of_le_of_ne (hg1 u (hUS hu)) h2) hd
      · exact Or.inr h
    refine hD.subset_left_of_subset_union hGU isClosed_closure.isOpen_compl ?_ hcov
      ⟨G w, hwD, w, hKU hwK₁, rfl⟩
    exact disjoint_compl_right.mono_left subset_closure
  exact hDB (hDU.trans (image_mono (subset_closure.trans hUB)))

end CriticalFK.P301
