import CriticalFK.P227UniformArc

/-! Lemma 6.12 for infinitely many fans, first half (pp. 101–102). One fan is the
reference. A passage of any other fan stays in the common part A' of the two callers; it
is compared with the crosscuts of the reference fan only. Finitely many of these meet
all such passages. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open P222 InteractingSLE.Foundations.ThetaCurve

/-- A passage of another fan, read in the reference caller U. It lies in the common part
A' ⊆ V. Interior points are on the common trace; a crosscut in V which it visits twice is
visited inside (two visits, p. 102); it has no piece on the boundary. -/
structure Foreign (U : Window) (p : ℕ → Curve) (V A' : Set Sph) (c : Curve) : Prop where
  simple : c.Simple
  inside : c.trace ⊆ closure (onSphere U)
  near : c.trace ⊆ A'
  on : ∀ r ∈ unitInterval, c.run r ∈ onSphere U →
    ∃ g ∈ S10.fanExcursions U p, c.run r ∈ g.openTrace
  two : ∀ g ∈ S10.fanExcursions U p, g.trace ⊆ V → ∀ s t r₁ r₂ : ℝ, 0 ≤ s → s < r₁ → r₁ < r₂ →
    r₂ < t → t ≤ 1 → c.run r₁ ∈ g.trace → c.run r₂ ∈ g.trace → ∃ r ∈ Ioo s t, c.run r ∈ g.openTrace
  free : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Ioo s t, c.run r ∈ onSphere U

variable {U : Window} {x : Sph} {p : ℕ → Curve} {V A' : Set Sph}

theorem core_points (h : S11.GeometricFan U x p) {K : Set Sph} (hK : IsCompact K)
    (hKU : K ⊆ onSphere U) : ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧
      ∀ z ∈ K, (∃ g ∈ S10.fanExcursions U p, z ∈ g.openTrace) → ∃ g ∈ F, z ∈ g.openTrace := by
  obtain ⟨F, hF, hfin, hh⟩ := core_hits h hK hKU
  refine ⟨F, hF, hfin, ?_⟩
  rintro z hz ⟨g, ⟨n, s, t, hs, hst, ht, e, -⟩, hg⟩
  rw [e, openTrace_part (h.2.2.2.2.1 n).1 hs hst ht] at hg
  obtain ⟨r, hr, rfl⟩ := hg
  exact hh n r ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩ hz

/-- All foreign passages with ends in S are met by F. -/
def Met (U : Window) (p : ℕ → Curve) (V A' : Set Sph) (F : Set Curve) (S : Set (Sph × Sph)) : Prop :=
  ∀ c, Foreign U p V A' c → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ((c.run s, c.run t) ∈ S ∨ (c.run t, c.run s) ∈ S) → ∃ r ∈ Ioo s t, ∃ g ∈ F, c.run r ∈ g.openTrace

theorem met_interior (h : S11.GeometricFan U x p) {a : Sph} (ha : a ∈ onSphere U) :
    ∃ N ∈ 𝓝 a, ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧ Met U p V A' F (N ×ˢ univ) ∧
      Met U p V A' F (univ ×ˢ N) := by
  obtain ⟨K, hK, haK, hKU⟩ := exists_compact_subset (open_of_fan h) ha
  obtain ⟨F, hF, hfin, hh⟩ := core_points h hK hKU
  have key : ∀ c, Foreign U p V A' c → ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      (c.run s ∈ interior K ∨ c.run t ∈ interior K) → ∃ r ∈ Ioo s t, ∃ g ∈ F, c.run r ∈ g.openTrace := by
    intro c hc s t hs hst ht hV
    have hop : IsOpen (c.run ⁻¹' interior K) := isOpen_interior.preimage (continuous_run _)
    obtain ⟨r, hr, hrK⟩ : ∃ r ∈ Ioo s t, c.run r ∈ interior K := by
      rcases hV with hV | hV
      · obtain ⟨r, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem
          (mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hV)) (Ioo_mem_nhdsGT hst))
        exact ⟨r, h2, h1⟩
      · obtain ⟨r, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem
          (mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hV)) (Ioo_mem_nhdsLT hst))
        exact ⟨r, h2, h1⟩
    have hK' := interior_subset hrK
    exact ⟨r, hr, hh _ hK' (hc.on r ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩ (hKU hK'))⟩
  exact ⟨interior K, isOpen_interior.mem_nhds haK, F, hF, hfin,
    fun c hc s t a1 a2 a3 d => key c hc s t a1 a2 a3 (d.imp And.left And.left),
    fun c hc s t a1 a2 a3 d => key c hc s t a1 a2 a3 (d.symm.imp And.right And.right)⟩

theorem met_boundary (h : S11.GeometricFan U x p) (hV : IsOpen V) (hA' : IsClosed A') (hAV : A' ⊆ V)
    {a b : Sph} (ha : a ∈ frontier (onSphere U)) (hb : b ∈ frontier (onSphere U)) (hab : a ≠ b) :
    ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧
      ∃ Na ∈ 𝓝 a, ∃ Nb ∈ 𝓝 b, Met U p V A' F (Na ×ˢ Nb) := by
  have hO := open_of_fan h
  obtain ⟨ψ, hψ, hinj, hmaps, hball, hsurj⟩ := exists_disk_coord h.2.1.1
  have hfr : ∀ y ∈ frontier (onSphere U), ‖ψ y‖ = 1 := fun y hy => by
    have hy' := frontier_subset_closure hy
    refine le_antisymm (mem_closedBall_zero_iff.1 (hmaps hy')) (not_lt.1 fun hn => ?_)
    rw [hO.frontier_eq] at hy
    exact hy.2 ((hball y hy').1 (mem_ball_zero_iff.2 hn))
  have hcl : ∀ g ∈ S10.fanExcursions U p, g.trace ⊆ closure (onSphere U) := fun g hg y hy => by
    have hc := h.2.2.1.1 g hg
    rcases trace_cases hy with h1 | rfl | rfl
    · exact subset_closure (hc.2.1 h1)
    · exact frontier_subset_closure hc.2.2.1
    · exact frontier_subset_closure hc.2.2.2
  let G := {g : Curve // g ∈ S10.fanExcursions U p ∧ (g.trace ⊆ V ∨ Disjoint g.trace A')}
  have hG : ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ, 0 < δ → δ < 2 →
      ∃ (g : G) (E : Set ℂ), IsGate (ψ '' g.1.trace) E z δ := by
    intro z hz δ hδ hδ2
    obtain ⟨w, hw, rfl⟩ := hsurj (mem_sphere_zero_iff_norm.2 hz)
    obtain ⟨N, hN, hNb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hψ w (frontier_subset_closure hw) (ball_mem_nhds _ hδ))
    obtain ⟨N', hN', hside⟩ : ∃ N' ∈ 𝓝 w, N' ⊆ V ∨ Disjoint N' A' := by
      by_cases hwA : w ∈ A'
      · exact ⟨V, hV.mem_nhds (hAV hwA), Or.inl Subset.rfl⟩
      · exact ⟨A'ᶜ, hA'.isOpen_compl.mem_nhds hwA, Or.inr disjoint_compl_left⟩
    obtain ⟨ε, hε, hεN⟩ := small_ball (inter_mem hN hN')
    obtain ⟨g, hg, hgε⟩ := h.2.2.2.1 w hw ε hε
    have hgN' : g.trace ⊆ N' := fun y hy => (hεN (hgε hy)).2
    have hc := h.2.2.1.1 g hg
    have hgm : MapsTo g.run (Icc 0 1) (closure (onSphere U)) := fun y hy =>
      hcl g hg (mem_image_of_mem _ hy)
    have harc : IsArcFrom (ψ ∘ g.run) (ψ g.start) (ψ g.finish) :=
      ⟨hψ.comp (continuous_run g).continuousOn hgm, hinj.comp hc.1 hgm, rfl, rfl⟩
    have e : arc (ψ ∘ g.run) = ψ '' g.trace := image_comp _ _ _
    obtain ⟨E, hE⟩ := exists_gate harc (mem_sphere_zero_iff_norm.2 (hfr _ hc.2.2.1))
      (mem_sphere_zero_iff_norm.2 (hfr _ hc.2.2.2))
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hball _ (hgm (Ioo_subset_Icc_self hy))).2 (hc.2.1 (mem_image_of_mem _ hy)))
      hz hδ2 (by
        rw [e]; rintro _ ⟨y, hy, rfl⟩
        exact hNb ⟨(hεN (hgε hy)).1, hcl g hg hy⟩)
    rw [e] at hE
    exact ⟨⟨g, hg, hside.imp hgN'.trans fun hd => hd.mono_left hgN'⟩, E, hE⟩
  have ha' := frontier_subset_closure ha
  have hb' := frontier_subset_closure hb
  obtain ⟨Va, Vb, K, F, hF, hVa, hVb, haV, hbV, hK, hKb, hpass⟩ :=
    plane_passage (fun g : G => ψ '' g.1.trace) hG
      (fun e => hab (hinj ha' hb' e)) (hfr a ha) (hfr b hb)
  obtain ⟨Wa, hWa, ea⟩ := continuousOn_iff'.1 hψ Va hVa
  obtain ⟨Wb, hWb, eb⟩ := continuousOn_iff'.1 hψ Vb hVb
  have hKU : closure (onSphere U) ∩ ψ ⁻¹' K ⊆ onSphere U :=
    fun y hy => (hball y hy.1).1 (hKb hy.2)
  obtain ⟨F', hF', hfin', hcore⟩ := core_points h
    (hψ.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed).isCompact hKU
  refine ⟨F' ∪ Subtype.val '' F, union_subset hF' (by rintro _ ⟨g, _, rfl⟩; exact g.2.1),
    hfin'.union (hF.image _), Wa, hWa.mem_nhds (ea.subset ⟨haV, ha'⟩).1,
    Wb, hWb.mem_nhds (eb.subset ⟨hbV, hb'⟩).1, ?_⟩
  intro c hc s t hs hst ht hends
  have hI : ∀ r ∈ Icc s t, r ∈ unitInterval := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hcli : ∀ r ∈ Icc s t, c.run r ∈ closure (onSphere U) := fun r hr =>
    hc.inside (mem_image_of_mem _ (hI r hr))
  have is := left_mem_Icc.2 hst.le
  have it := right_mem_Icc.2 hst.le
  have key := hpass (ψ ∘ c.run) s t hst
    (hψ.comp (continuous_run _).continuousOn hcli) (fun r hr => hmaps (hcli r hr))
    (by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(ea.superset ⟨h1, hcli s is⟩).1, (eb.superset ⟨h2, hcli t it⟩).1⟩
      · exact Or.inr ⟨(ea.superset ⟨h1, hcli t it⟩).1, (eb.superset ⟨h2, hcli s is⟩).1⟩)
  rcases key with ⟨r, hr, hrK⟩ | ⟨g, hg, r₁, r₂, h1, h2, h3, e1, e2⟩
  · have hr' := Ioo_subset_Icc_self hr
    obtain ⟨g, hg, hh⟩ := hcore _ ⟨hcli r hr', hrK⟩ (hc.on r (hI r hr') (hKU ⟨hcli r hr', hrK⟩))
    exact ⟨r, hr, g, Or.inl hg, hh⟩
  · have back : ∀ r ∈ Icc s t, ψ (c.run r) ∈ ψ '' g.1.trace → c.run r ∈ g.1.trace := by
      rintro r hr ⟨y, hy, e⟩
      exact hinj (hcl _ g.2.1 hy) (hcli r hr) e ▸ hy
    have j1 : r₁ ∈ Icc s t := ⟨h1.le, (h2.trans h3).le⟩
    have e1' := back r₁ j1 e1
    have e2' := back r₂ ⟨(h1.trans h2).le, h3.le⟩ e2
    have hgV : g.1.trace ⊆ V := g.2.2.resolve_right fun hd =>
      Set.disjoint_left.1 hd e1' (hc.near (mem_image_of_mem _ (hI r₁ j1)))
    obtain ⟨r, hr, hh⟩ := hc.two g.1 g.2.1 hgV s t r₁ r₂ hs h1 h2 h3 ht e1' e2'
    exact ⟨r, hr, g.1, Or.inr (mem_image_of_mem _ hg), hh⟩

/-- **Finitely many reference crosscuts meet every passage of every fan.** -/
theorem passages_met (h : S11.GeometricFan U x p) (hV : IsOpen V) (hA' : IsClosed A') (hAV : A' ⊆ V)
    {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧ Met U p V A' F (A ×ˢ B) := by
  have hcomp : IsCompact ((A ∩ closure (onSphere U)) ×ˢ (B ∩ closure (onSphere U))) :=
    (hA.inter isClosed_closure).isCompact.prod (hB.inter isClosed_closure).isCompact
  have mono : ∀ {F : Set Curve} {S T : Set (Sph × Sph)}, S ⊆ T → Met U p V A' F T →
      Met U p V A' F S := fun hST h3 c hc s t a1 a2 a3 d =>
    h3 c hc s t a1 a2 a3 (d.imp (@hST _) (@hST _))
  have key := hcomp.induction_on
    (p := fun S => ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧ Met U p V A' F S)
    ⟨∅, empty_subset _, finite_empty, fun c _ s t _ _ _ hh => hh.elim False.elim False.elim⟩
    (fun S T hST ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, mono hST h3⟩)
    (fun S T ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩ => ⟨F ∪ F', union_subset h1 h1', h2.union h2',
      fun c hc s t a1 a2 a3 d => by
        have : ((c.run s, c.run t) ∈ S ∨ (c.run t, c.run s) ∈ S) ∨
          ((c.run s, c.run t) ∈ T ∨ (c.run t, c.run s) ∈ T) := by
          rcases d with (d | d) | (d | d)
          · exact Or.inl (Or.inl d)
          · exact Or.inr (Or.inl d)
          · exact Or.inl (Or.inr d)
          · exact Or.inr (Or.inr d)
        rcases this with d | d
        · obtain ⟨r, hr, g, hg, hh⟩ := h3 c hc s t a1 a2 a3 d
          exact ⟨r, hr, g, Or.inl hg, hh⟩
        · obtain ⟨r, hr, g, hg, hh⟩ := h3' c hc s t a1 a2 a3 d
          exact ⟨r, hr, g, Or.inr hg, hh⟩⟩)
    (by
      rintro ⟨a, b⟩ ⟨⟨haA, ha⟩, ⟨hbB, hb⟩⟩
      have hab : a ≠ b := by rintro rfl; exact Set.disjoint_left.1 hAB haA hbB
      by_cases haU : a ∈ onSphere U
      · obtain ⟨N, hN, F, h1, h2, h3, -⟩ := met_interior (V := V) (A' := A') h haU
        exact ⟨N ×ˢ univ, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hN univ_mem), F, h1, h2, h3⟩
      by_cases hbU : b ∈ onSphere U
      · obtain ⟨N, hN, F, h1, h2, -, h3⟩ := met_interior (V := V) (A' := A') h hbU
        exact ⟨univ ×ˢ N, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds univ_mem hN), F, h1, h2, h3⟩
      have hO := (open_of_fan h).frontier_eq
      obtain ⟨F, h1, h2, Na, hNa, Nb, hNb, h3⟩ :=
        met_boundary h hV hA' hAV (hO ▸ ⟨ha, haU⟩) (hO ▸ ⟨hb, hbU⟩) hab
      exact ⟨Na ×ˢ Nb, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hNa hNb), F, h1, h2, h3⟩)
  obtain ⟨F, h1, h2, h3⟩ := key
  refine ⟨F, h1, h2, fun c hc s t hs hst ht d => ?_⟩
  have c1 : c.run s ∈ closure (onSphere U) := hc.inside (mem_image_of_mem _ ⟨hs, hst.le.trans ht⟩)
  have c2 : c.run t ∈ closure (onSphere U) := hc.inside (mem_image_of_mem _ ⟨hs.trans hst.le, ht⟩)
  exact h3 c hc s t hs hst ht
    (d.imp (fun d => ⟨⟨d.1, c1⟩, ⟨d.2, c2⟩⟩) (fun d => ⟨⟨d.1, c2⟩, ⟨d.2, c1⟩⟩))

end CriticalFK.P227
#print axioms CriticalFK.P227.passages_met
