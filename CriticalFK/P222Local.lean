import CriticalFK.P222Passage
import CriticalFK.P222Fan
import CriticalFK.P222Prefix
import CriticalFK.P222Chart
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N38_1FinVis
import IGBlueprint.Lib.N51_2FinSfx

/-! Finitely many excursions of a fan meet every passage of every branch between
two disjoint compact sets. -/
noncomputable section
open Set Topology Metric Filter IGBlueprint
open InteractingSLE.Foundations.ThetaCurve
open scoped Classical
namespace CriticalFK.P222

theorem trace_cases {c : Curve} {y : Sph} (h : y ∈ c.trace) :
    y ∈ c.openTrace ∨ y = c.start ∨ y = c.finish := by
  obtain ⟨x, hx, rfl⟩ := h
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · exact Or.inr (Or.inl (by rw [← h0]; rfl))
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · exact Or.inr (Or.inr (by rw [h1]; rfl))
  · exact Or.inl ⟨x, ⟨h0, h1⟩, rfl⟩

theorem small_ball {w : Sph} {N : Set Sph} (hN : N ∈ 𝓝 w) : ∃ ε > 0, sBall w ε ⊆ N := by
  obtain ⟨V, hVN, hV, hw⟩ := _root_.mem_nhds_iff.1 hN
  rcases Vᶜ.eq_empty_or_nonempty with e | hne
  · exact ⟨1, one_pos, fun y _ => hVN (compl_empty_iff.1 e ▸ mem_univ y)⟩
  obtain ⟨z, hz, hmin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hne
    (IGBlueprint.Lib.CurveRepMeasurable.continuous_sdist.comp
      (Continuous.prodMk_right w)).continuousOn
  refine ⟨sdist w z, IGBlueprint.Lib.N38_1Fin.sdist_pos fun he => hz (he ▸ hw), fun y hy => ?_⟩
  by_contra hn
  have h1 : sdist w z ≤ sdist w y := hmin (show y ∈ Vᶜ from fun h => hn (hVN h))
  exact absurd h1 (not_le.2 hy)

section
variable {U : Window} {x : Sph} {p : ℕ → Curve}

theorem open_of_fan (h : S11.GeometricFan U x p) : IsOpen (onSphere U) :=
  (IGBlueprint.Lib.N46_1.disk_rim _ h.2.1.1).1

theorem mem_open (h : S11.GeometricFan U x p) {g : Curve} (hg : g ∈ S10.fanExcursions U p)
    {y : Sph} (hy : y ∈ g.trace) (hyU : y ∈ onSphere U) : y ∈ g.openTrace := by
  have hc := h.2.2.1.1 g hg
  have hO := (open_of_fan h).frontier_eq
  rcases trace_cases hy with h1 | rfl | rfl
  · exact h1
  · exact absurd hyU (hO ▸ hc.2.2.1).2
  · exact absurd hyU (hO ▸ hc.2.2.2).2

/-- Finitely many excursions contain all visits of a compact interior set. -/
theorem core_hits (h : S11.GeometricFan U x p) {K : Set Sph} (hK : IsCompact K)
    (hKU : K ⊆ onSphere U) : ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧
      ∀ i, ∀ r ∈ unitInterval, (p i).run r ∈ K → ∃ g ∈ F, (p i).run r ∈ g.openTrace := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, finite_empty, fun i r _ hr => hr.elim⟩
  have hO := open_of_fan h
  obtain ⟨z, hz, hmin⟩ := (hK.prod (isClosed_frontier (s := onSphere U)).isCompact).exists_isMinOn
    (hne.prod ⟨x, h.1⟩) IGBlueprint.Lib.CurveRepMeasurable.continuous_sdist.continuousOn
  have hε : 0 < sdist z.1 z.2 := IGBlueprint.Lib.N38_1Fin.sdist_pos fun he => by
    have h2 := hz.2
    rw [hO.frontier_eq] at h2
    exact h2.2 (he ▸ hKU hz.1)
  have hfin := h.2.2.1.2.2 _ hε
  obtain ⟨F, hF, hbij⟩ := exists_subset_bijOn
    {a | a ∈ S10.fanExcursions U p ∧ sdist z.1 z.2 ≤ sDiam a.trace} Curve.trace
  refine ⟨F, fun a ha => (hF ha).1, ?_, ?_⟩
  · refine hbij.finite_iff_finite.2 (hfin.subset ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, rfl, ha.2⟩
  · intro i r hr hrK
    have hb := h.2.2.2.2.1 i
    obtain ⟨a, ha, hra⟩ := exists_excursion hO hb.1 (hb.2.1.symm ▸ h.1) hb.2.2.1 hb.2.2.2 hr
      (hKU hrK)
    have haf : a ∈ S10.fanExcursions U p := ⟨i, ha⟩
    have hrt : (p i).run r ∈ a.trace := image_mono Ioo_subset_Icc_self hra
    have hd : sdist z.1 z.2 ≤ sDiam a.trace :=
      (hmin (⟨hrK, (h.2.2.1.1 a haf).2.2.1⟩ : ((p i).run r, a.start) ∈ K ×ˢ _)).trans
        (IGBlueprint.Lib.N51_2Fin.le_diam hrt (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
    obtain ⟨g, hg, e⟩ := hbij.surjOn (mem_image_of_mem Curve.trace ⟨haf, hd⟩)
    exact ⟨g, hg, mem_open h (hF hg).1 (e ▸ hrt) (hKU hrK)⟩

/-- The statement for passages between two neighborhoods. -/
def Hits (p : ℕ → Curve) (F : Set Curve) (S : Set (Sph × Sph)) : Prop :=
  ∀ i s t, 0 ≤ s → s < t → t ≤ 1 →
    (((p i).run s, (p i).run t) ∈ S ∨ ((p i).run t, (p i).run s) ∈ S) →
    ∃ r ∈ Ioo s t, ∃ g ∈ F, (p i).run r ∈ g.openTrace

theorem interior_case (h : S11.GeometricFan U x p) {a : Sph} (ha : a ∈ onSphere U) :
    ∃ V ∈ 𝓝 a, ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧
      ∀ i s t, 0 ≤ s → s < t → t ≤ 1 → ((p i).run s ∈ V ∨ (p i).run t ∈ V) →
        ∃ r ∈ Ioo s t, ∃ g ∈ F, (p i).run r ∈ g.openTrace := by
  obtain ⟨K, hK, haK, hKU⟩ := exists_compact_subset (open_of_fan h) ha
  obtain ⟨F, hF, hfin, hh⟩ := core_hits h hK hKU
  refine ⟨interior K, isOpen_interior.mem_nhds haK, F, hF, hfin, ?_⟩
  intro i s t hs hst ht hV
  have hop : IsOpen ((p i).run ⁻¹' interior K) := isOpen_interior.preimage (continuous_run _)
  have : ∃ r ∈ Ioo s t, (p i).run r ∈ interior K := by
    rcases hV with hV | hV
    · obtain ⟨r, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem
        (mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hV)) (Ioo_mem_nhdsGT hst))
      exact ⟨r, h2, h1⟩
    · obtain ⟨r, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem
        (mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hV)) (Ioo_mem_nhdsLT hst))
      exact ⟨r, h2, h1⟩
  obtain ⟨r, hr, hrK⟩ := this
  exact ⟨r, hr, hh i r ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩ (interior_subset hrK)⟩

theorem boundary_case (h : S11.GeometricFan U x p) {a b : Sph}
    (ha : a ∈ frontier (onSphere U)) (hb : b ∈ frontier (onSphere U)) (hab : a ≠ b) :
    ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧
      ∃ Va ∈ 𝓝 a, ∃ Vb ∈ 𝓝 b, Hits p F (Va ×ˢ Vb) := by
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
  have hG : ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ, 0 < δ → δ < 2 →
      ∃ (g : S10.fanExcursions U p) (E : Set ℂ), IsGate (ψ '' g.1.trace) E z δ := by
    intro z hz δ hδ hδ2
    obtain ⟨w, hw, rfl⟩ := hsurj (mem_sphere_zero_iff_norm.2 hz)
    obtain ⟨N, hN, hNb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hψ w (frontier_subset_closure hw) (ball_mem_nhds _ hδ))
    obtain ⟨ε, hε, hεN⟩ := small_ball hN
    obtain ⟨g, hg, hgε⟩ := h.2.2.2.1 w hw ε hε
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
        exact hNb ⟨hεN (hgε hy), hcl g hg hy⟩)
    rw [e] at hE
    exact ⟨⟨g, hg⟩, E, hE⟩
  have ha' := frontier_subset_closure ha
  have hb' := frontier_subset_closure hb
  obtain ⟨Va, Vb, K, F, hF, hVa, hVb, haV, hbV, hK, hKb, hpass⟩ :=
    plane_passage (fun g : S10.fanExcursions U p => ψ '' g.1.trace) hG
      (fun e => hab (hinj ha' hb' e)) (hfr a ha) (hfr b hb)
  obtain ⟨Wa, hWa, ea⟩ := continuousOn_iff'.1 hψ Va hVa
  obtain ⟨Wb, hWb, eb⟩ := continuousOn_iff'.1 hψ Vb hVb
  obtain ⟨F', hF', hfin', hcore⟩ := core_hits h
    (K := closure (onSphere U) ∩ ψ ⁻¹' K)
    (hψ.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed).isCompact
    (fun y hy => (hball y hy.1).1 (hKb hy.2))
  refine ⟨F' ∪ Subtype.val '' F, union_subset hF' (by rintro _ ⟨g, _, rfl⟩; exact g.2),
    hfin'.union (hF.image _), Wa, hWa.mem_nhds (ea.subset ⟨haV, ha'⟩).1,
    Wb, hWb.mem_nhds (eb.subset ⟨hbV, hb'⟩).1, ?_⟩
  intro i s t hs hst ht hends
  have hI : ∀ r ∈ Icc s t, r ∈ unitInterval := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hcli : ∀ r ∈ Icc s t, (p i).run r ∈ closure (onSphere U) := fun r hr =>
    (h.2.2.2.2.1 i).2.2.2 (mem_image_of_mem _ (hI r hr))
  have is := left_mem_Icc.2 hst.le
  have it := right_mem_Icc.2 hst.le
  have key := hpass (ψ ∘ (p i).run) s t hst
    (hψ.comp (continuous_run _).continuousOn hcli) (fun r hr => hmaps (hcli r hr))
    (by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(ea.superset ⟨h1, hcli s is⟩).1, (eb.superset ⟨h2, hcli t it⟩).1⟩
      · exact Or.inr ⟨(ea.superset ⟨h1, hcli t it⟩).1, (eb.superset ⟨h2, hcli s is⟩).1⟩)
  rcases key with ⟨r, hr, hrK⟩ | ⟨g, hg, r₁, r₂, h1, h2, h3, e1, e2⟩
  · have hr' := Ioo_subset_Icc_self hr
    obtain ⟨g, hg, hh⟩ := hcore i r (hI r hr') ⟨hcli r hr', hrK⟩
    exact ⟨r, hr, g, Or.inl hg, hh⟩
  · have back : ∀ r ∈ Icc s t, ψ ((p i).run r) ∈ ψ '' g.1.trace → (p i).run r ∈ g.1.trace := by
      rintro r hr ⟨y, hy, e⟩
      exact hinj (hcl _ g.2 hy) (hcli r hr) e ▸ hy
    have e1' := back r₁ ⟨h1.le, (h2.trans h3).le⟩ e1
    have e2' := back r₂ ⟨(h1.trans h2).le, h3.le⟩ e2
    obtain ⟨j, u, v, hu, huv, hv, eg, -⟩ := g.2
    rw [eg] at e1' e2'
    obtain ⟨r, hr, hh⟩ := two_visits (h.2.2.2.2.1 i).1 (h.2.2.2.2.1 j).1
      (fun r hr q hq e => common_prefix_eq (h.2.2.2.2.1 i).1 (h.2.2.2.2.1 j).1
        (h.2.2.2.2.2.1 i j) hr hq e) hu huv hv hs h1 h2 h3 ht e1' e2'
    exact ⟨r, hr, g.1, Or.inr (mem_image_of_mem _ hg), by rw [eg]; exact hh⟩

/-- **Finitely many excursions meet every passage.** -/
theorem passages_hit (h : S11.GeometricFan U x p) {A B : Set Sph} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧ Hits p F (A ×ˢ B) := by
  have hcomp : IsCompact ((A ∩ closure (onSphere U)) ×ˢ (B ∩ closure (onSphere U))) :=
    (hA.inter isClosed_closure).isCompact.prod (hB.inter isClosed_closure).isCompact
  have key := hcomp.induction_on
    (p := fun S => ∃ F ⊆ S10.fanExcursions U p, F.Finite ∧ Hits p F S)
    ⟨∅, empty_subset _, finite_empty, fun i s t _ _ _ hh => hh.elim False.elim False.elim⟩
    (fun S T hST ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, fun i s t a b c d =>
      h3 i s t a b c (d.imp (@hST _) (@hST _))⟩)
    (fun S T ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩ => ⟨F ∪ F', union_subset h1 h1', h2.union h2',
      fun i s t a b c d => by
        have : (((p i).run s, (p i).run t) ∈ S ∨ ((p i).run t, (p i).run s) ∈ S) ∨
          (((p i).run s, (p i).run t) ∈ T ∨ ((p i).run t, (p i).run s) ∈ T) := by
          rcases d with (d | d) | (d | d)
          · exact Or.inl (Or.inl d)
          · exact Or.inr (Or.inl d)
          · exact Or.inl (Or.inr d)
          · exact Or.inr (Or.inr d)
        rcases this with d | d
        · obtain ⟨r, hr, g, hg, hh⟩ := h3 i s t a b c d
          exact ⟨r, hr, g, Or.inl hg, hh⟩
        · obtain ⟨r, hr, g, hg, hh⟩ := h3' i s t a b c d
          exact ⟨r, hr, g, Or.inr hg, hh⟩⟩)
    (by
      rintro ⟨a, b⟩ ⟨⟨haA, ha⟩, ⟨hbB, hb⟩⟩
      have hab : a ≠ b := by rintro rfl; exact Set.disjoint_left.1 hAB haA hbB
      by_cases haU : a ∈ onSphere U
      · obtain ⟨V, hV, F, h1, h2, h3⟩ := interior_case h haU
        exact ⟨V ×ˢ univ, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hV univ_mem), F, h1, h2,
          fun i s t a b c d => h3 i s t a b c (d.imp And.left And.left)⟩
      by_cases hbU : b ∈ onSphere U
      · obtain ⟨V, hV, F, h1, h2, h3⟩ := interior_case h hbU
        exact ⟨univ ×ˢ V, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds univ_mem hV), F, h1, h2,
          fun i s t a b c d => h3 i s t a b c (d.symm.imp And.right And.right)⟩
      have hO := (open_of_fan h).frontier_eq
      obtain ⟨F, h1, h2, Va, hVa, Vb, hVb, h3⟩ :=
        boundary_case h (hO ▸ ⟨ha, haU⟩) (hO ▸ ⟨hb, hbU⟩) hab
      exact ⟨Va ×ˢ Vb, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hVa hVb), F, h1, h2, h3⟩)
  obtain ⟨F, h1, h2, h3⟩ := key
  refine ⟨F, h1, h2, fun i s t hs hst ht d => ?_⟩
  have c1 : (p i).run s ∈ closure (onSphere U) :=
    (h.2.2.2.2.1 i).2.2.2 (mem_image_of_mem _ ⟨hs, hst.le.trans ht⟩)
  have c2 : (p i).run t ∈ closure (onSphere U) :=
    (h.2.2.2.2.1 i).2.2.2 (mem_image_of_mem _ ⟨hs.trans hst.le, ht⟩)
  exact h3 i s t hs hst ht
    (d.imp (fun d => ⟨⟨d.1, c1⟩, ⟨d.2, c2⟩⟩) (fun d => ⟨⟨d.1, c2⟩, ⟨d.2, c1⟩⟩))
end

end CriticalFK.P222
