import CriticalFK.P227UniformCallers

/-! One finite list of directed interior markers for all callers of one local pattern
(L6.12 as P6.14 uses it, pp. 102 and 106). The copies may be infinitely many. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open P222

theorem marker_map {F : SphereMap} (hF : CallerMap F) {a : Curve}
    (ha : S11.IsInteriorMarker (onSphere dWin) a) :
    S11.IsInteriorMarker (F '' disc) (a.map F) ∧ (a.map F).trace = F '' a.trace := by
  have hd : a.trace ⊆ disc := by have := ha.2.2; rwa [dWin_sphere] at this
  have hc : a.trace ⊆ closure disc := hd.trans subset_closure
  have ht := N4_1.trace_map_compact compact_cdisc hc hF.cont
  refine ⟨⟨N9_3Fin.simple_map' compact_cdisc ha.1 hc hF.cont hF.inj, ?_,
    ht.trans_subset (image_mono hd)⟩, ht⟩
  show (a.map F).trace.Nontrivial
  rw [ht]
  obtain ⟨u, hu, v, hv, hne⟩ := ha.2.1
  exact ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hv,
    fun e => hne (hF.inj (hc hu) (hc hv) e)⟩

/-- **The markers of one caller serve all callers of its local pattern.** -/
theorem caller_markers {F₀ : SphereMap} {p₀ : ℕ → Curve} {x₀ : Sph} (hF₀ : CallerMap F₀)
    (h₀ : S11.GeometricFan dWin x₀ p₀) {V C A B : Set Sph} (hV : IsOpen V) (hC : IsClosed C)
    (hCV : C ⊆ V) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker (F₀ '' disc) a) ∧
      ∀ (F : SphereMap) (x : Sph) (p : ℕ → Curve), CallerMap F → S11.GeometricFan dWin x p →
        Agree F₀ F p₀ p V → ∀ (i : ℕ) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 →
          ((p i).map F).run '' Icc s t ⊆ C → ((p i).map F).run s ∈ A → ((p i).map F).run t ∈ B →
            ∃ a ∈ M, S11.Traverses ((p i).map F) a s t := by
  have cl : ∀ {S : Set Sph}, IsClosed S → IsClosed (closure disc ∩ F₀ ⁻¹' S) := fun hS =>
    hF₀.cont.preimage_isClosed_of_isClosed isClosed_closure hS
  obtain ⟨O, hO, eO⟩ := continuousOn_iff'.1 hF₀.cont V hV
  have hO1 : ∀ z ∈ closure disc, z ∈ O → F₀ z ∈ V := fun z hz hzO => (eO.superset ⟨hzO, hz⟩).1
  obtain ⟨M, hM, hMt⟩ := uniform_markers (V := O) (A' := closure disc ∩ F₀ ⁻¹' C) h₀ hO (cl hC)
    (fun z hz => (eO.subset ⟨hCV hz.2, hz.1⟩).1) (cl hA) (cl hB)
    (Set.disjoint_left.2 fun z h1 h2 => Set.disjoint_left.1 hAB h1.2 h2.2)
  let L := M.map fun a => a.map F₀
  have hL : ∀ b ∈ L, ∃ a ∈ M, b = a.map F₀ := fun b hb => by
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hb; exact ⟨a, ha, e.symm⟩
  refine ⟨L ++ L.map Curve.rev, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨a, ha, rfl⟩ := hL b hb
      exact (marker_map hF₀ (hM a ha)).1
    · obtain ⟨b', hb', e'⟩ := List.mem_map.1 hb
      obtain ⟨a, ha, e⟩ := hL b' hb'
      rw [← e', e]
      exact interior_rev (marker_map hF₀ (hM a ha)).1
  intro F x p hF h ag i s t hs hst ht hin hsA htB
  set P := p i with hP
  have hPs := (h.2.2.2.2.1 i).1
  have hPd : P.trace ⊆ closure disc := by
    have := (h.2.2.2.2.1 i).2.2.2; rwa [dWin_sphere] at this
  have hne : ¬ P.trace.Subsingleton := fun hh => zero_ne_one (α := ℝ)
    (hPs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (hh (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
      (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)))
  obtain ⟨hmono, -, hsur, -, -, hrun, -⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc hPd hF.cont hF.inj hne
  have hQs : (P.map F).Simple := N9_3Fin.simple_map' compact_cdisc hPs hPd hF.cont hF.inj
  have hsI : s ∈ unitInterval := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ unitInterval := ⟨hs.trans hst.le, ht⟩
  obtain ⟨u, hu⟩ := hsur ⟨s, hsI⟩
  obtain ⟨v, hv⟩ := hsur ⟨t, htI⟩
  have huv : u < v := hmono.lt_iff_lt.1 (by rw [hu, hv]; exact hst)
  have eu : (P.map F).run s = F (P.run u) := by have := hrun u; rwa [hu] at this
  have ev : (P.map F).run t = F (P.run v) := by have := hrun v; rwa [hv] at this
  have him : F '' (P.run '' Icc (u:ℝ) v) ⊆ (P.map F).run '' Icc s t := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let w' : unitInterval := ⟨w, u.2.1.trans hw.1, hw.2.trans v.2.2⟩
    have h1 := hmono.monotone (show u ≤ w' from hw.1)
    have h2 := hmono.monotone (show w' ≤ v from hw.2)
    rw [hu] at h1
    rw [hv] at h2
    exact ⟨_, ⟨h1, h2⟩, hrun w'⟩
  obtain ⟨c, hc, ht1, ht2, ht3⟩ := foreign_passage hF hF₀ ag hV h₀ h hCV hO1 i u.2.1
    (show (u:ℝ) < v from huv) v.2.2 (him.trans hin)
  have hcd : c.trace ⊆ closure disc := by have := hc.inside; rwa [dWin_sphere] at this
  have m0 : c.start ∈ c.trace := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  have m1 : c.finish ∈ c.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  obtain ⟨a, ha, w₁, w₂, k1, k2, k3, k4⟩ := hMt c hc 0 1 le_rfl zero_lt_one le_rfl
    ⟨hcd m0, show F₀ c.start ∈ A by rw [ht2, ← eu]; exact hsA⟩
    ⟨hcd m1, show F₀ c.finish ∈ B by rw [ht3, ← ev]; exact htB⟩
  have hat : a.trace = c.run '' Icc w₁ w₂ := by rw [← k4]; exact N15_1.trace_part c k1.le k2.le k3.le
  obtain ⟨hmk, hmt⟩ := marker_map hF₀ (hM a ha)
  have hsub : (a.map F₀).trace ⊆ (P.map F).run '' Ioo s t := by
    rw [hmt, hat]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hwI : w ∈ unitInterval := ⟨k1.le.trans hw.1, hw.2.trans k3.le⟩
    have hwc : c.run w ∈ c.trace := mem_image_of_mem _ hwI
    obtain ⟨r, hr, e⟩ := him (ht1.subset (mem_image_of_mem _ hwc))
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, e⟩
    · rintro rfl
      have h5 : c.run w = c.run 0 := hF₀.inj (hcd hwc) (hcd m0) (e.symm.trans (eu.trans ht2.symm))
      exact (k1.trans_le hw.1).ne' (hc.simple hwI ⟨le_rfl, zero_le_one⟩ h5)
    · rintro rfl
      have h5 : c.run w = c.run 1 := hF₀.inj (hcd hwc) (hcd m1) (e.symm.trans (ev.trans ht3.symm))
      exact (hw.2.trans_lt k3).ne (hc.simple hwI ⟨zero_le_one, le_rfl⟩ h5)
  have haL : a.map F₀ ∈ L := List.mem_map.2 ⟨a, ha, rfl⟩
  rcases marker_in hQs hmk.1 hs ht hsub with h5 | h5
  · exact ⟨_, List.mem_append.2 (Or.inl haL), h5⟩
  · exact ⟨_, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, haL, rfl⟩)), h5⟩

/-- The same for the buffer passages of `S11.IsPassage`, in both directions. The band
between the two buffers lies in V. -/
theorem caller_passages {F₀ : SphereMap} {p₀ : ℕ → Curve} {x₀ : Sph} (hF₀ : CallerMap F₀)
    (h₀ : S11.GeometricFan dWin x₀ p₀) {V inner outer : Set Sph} (hV : IsOpen V)
    (hoV : closure outer ⊆ V) (hd : Disjoint (frontier inner) (frontier outer)) :
    ∃ M : List Curve, (∀ a ∈ M, S11.IsInteriorMarker (F₀ '' disc) a) ∧
      ∀ (F : SphereMap) (x : Sph) (p : ℕ → Curve), CallerMap F → S11.GeometricFan dWin x p →
        Agree F₀ F p₀ p V → ∀ (i : ℕ) (s t : ℝ), S11.IsPassage inner outer ((p i).map F) s t →
          ∃ a ∈ M, S11.Traverses ((p i).map F) a s t := by
  have hC : IsClosed (closure outer \ interior inner) := isClosed_closure.sdiff isOpen_interior
  have hCV : closure outer \ interior inner ⊆ V := sdiff_subset.trans hoV
  obtain ⟨M, hM, hMt⟩ := caller_markers hF₀ h₀ hV hC hCV isClosed_frontier isClosed_frontier hd
  obtain ⟨N, hN, hNt⟩ := caller_markers hF₀ h₀ hV hC hCV isClosed_frontier isClosed_frontier hd.symm
  refine ⟨M ++ N, fun a ha => (List.mem_append.1 ha).elim (hM a) (hN a), ?_⟩
  rintro F x p hF h ag i s t ⟨hs, hst, ht, hends, hband⟩
  have hin : ((p i).map F).run '' Icc s t ⊆ closure outer \ interior inner := by
    rw [← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image (continuous_run _)).trans
      (closure_minimal hband hC)
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a, ha, hh⟩ := hMt F x p hF h ag i s t hs hst ht hin h1 h2
    exact ⟨a, List.mem_append.2 (Or.inl ha), hh⟩
  · obtain ⟨a, ha, hh⟩ := hNt F x p hF h ag i s t hs hst ht hin h2 h1
    exact ⟨a, List.mem_append.2 (Or.inr ha), hh⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.caller_passages
