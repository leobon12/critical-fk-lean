import CriticalFK.P25Exist

/-! P25, labels of neighbours: arcs of the boundary seen in the chart of a cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- A connected part of an injective image of a compact set comes from a connected set. -/
theorem conn_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {g : X → Y}
    {C : Set X} (hC : IsCompact C) (hg : ContinuousOn g C) (hi : InjOn g C) {L : Set Y}
    (hL : IsConnected L) (hLC : L ⊆ g '' C) : IsConnected (C ∩ g ⁻¹' L) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hr : IsClosedEmbedding (C.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding
      fun x y h => Subtype.ext (hi x.2 y.2 h)
  have e1 : C.domRestrict g '' (C.domRestrict g ⁻¹' L) = L := by
    rw [image_preimage_eq_inter_range, range_domRestrict]; exact inter_eq_left.2 hLC
  have h1 : IsPreconnected (C.domRestrict g ⁻¹' L) :=
    hr.isInducing.isPreconnected_image.1 (by rw [e1]; exact hL.isPreconnected)
  have e2 : C ∩ g ⁻¹' L = Subtype.val '' (C.domRestrict g ⁻¹' L) := by
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩
  refine ⟨?_, by rw [e2]; exact h1.image _ continuous_subtype_val.continuousOn⟩
  obtain ⟨y, hy⟩ := hL.nonempty
  obtain ⟨x, hx, rfl⟩ := hLC hy
  exact ⟨x, hx, hy⟩

theorem icc_of {S : Set ℝ} (h1 : IsConnected S) (h2 : S.Nontrivial) : ∃ u v, u < v ∧ Icc u v ⊆ S := by
  obtain ⟨x, hx, y, hy, hne⟩ := h2
  rcases hne.lt_or_gt with h | h
  · exact ⟨x, y, h, h1.isPreconnected.ordConnected.out hx hy⟩
  · exact ⟨y, x, h, h1.isPreconnected.ordConnected.out hy hx⟩

theorem ray_closure {s : Side} : s.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩; exact (N4_5B.realPt_mem_frontier x).1

/-- An arc in the image of a ray under a chart comes from an interval of the ray. -/
theorem arc_pull {g : SphereMap} (hg : Gd g) {s : Side} {γ : ℝ → Sph} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hγ : ContinuousOn γ (Icc t₁ t₂)) (hi : InjOn γ (Icc t₁ t₂))
    (hs : γ '' Icc t₁ t₂ ⊆ g '' s.physicalRay) :
    ∃ u v, u < v ∧ Icc u v ⊆ s.ray ∧ ∀ x ∈ Icc u v, g (realPt x) ∈ γ '' Icc t₁ t₂ := by
  set L := γ '' Icc t₁ t₂ with hL
  have hLc : IsConnected L := (isConnected_Icc ht.le).image _ hγ
  have h1 := conn_pull isClosed_closure.isCompact hg.cont hg.inj hLc
    (hs.trans (image_mono ray_closure))
  have hMr : closure half ∩ g ⁻¹' L ⊆ s.physicalRay := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, e⟩ := hs hx'
    rw [← hg.inj (ray_closure hy) hx e]; exact hy
  have hemb : IsEmbedding realPt :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
  have e1 : realPt '' (realPt ⁻¹' (closure half ∩ g ⁻¹' L)) = closure half ∩ g ⁻¹' L := by
    rw [image_preimage_eq_inter_range]
    exact inter_eq_left.2 (hMr.trans (image_subset_range _ _))
  have h2 : IsPreconnected (realPt ⁻¹' (closure half ∩ g ⁻¹' L)) :=
    hemb.isInducing.isPreconnected_image.1 (by rw [e1]; exact h1.isPreconnected)
  have pull : ∀ t ∈ Icc t₁ t₂, ∃ x ∈ s.ray, g (realPt x) = γ t := fun t h => by
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hs (mem_image_of_mem γ h)
    exact ⟨x, hx, e⟩
  obtain ⟨x, hx, ex⟩ := pull t₁ (left_mem_Icc.2 ht.le)
  obtain ⟨y, hy, ey⟩ := pull t₂ (right_mem_Icc.2 ht.le)
  have mem : ∀ x ∈ s.ray, g (realPt x) ∈ L → x ∈ realPt ⁻¹' (closure half ∩ g ⁻¹' L) :=
    fun x hx h => ⟨ray_closure ⟨x, hx, rfl⟩, h⟩
  have hx' := mem x hx (by rw [ex]; exact mem_image_of_mem _ (left_mem_Icc.2 ht.le))
  have hy' := mem y hy (by rw [ey]; exact mem_image_of_mem _ (right_mem_Icc.2 ht.le))
  have hne : x ≠ y := by
    rintro rfl
    exact ht.ne (hi (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) (ex.symm.trans ey))
  obtain ⟨u, v, huv, h3⟩ := icc_of ⟨⟨x, hx'⟩, h2⟩ ⟨x, hx', y, hy', hne⟩
  refine ⟨u, v, huv, fun z hz => ?_, fun z hz => (h3 hz).2⟩
  obtain ⟨w, hw, e⟩ := hMr (h3 hz)
  have : w = z := Complex.ofReal_injective (OnePoint.coe_injective e)
  exact this ▸ hw

/-- The closure of a cell. -/
theorem Gd.closure_image {g : SphereMap} (hg : Gd g) {S : Set Sph} (hS : S ⊆ closure half) :
    closure (g '' S) = g '' closure S := by
  have h1 : closure S ⊆ closure half := closure_minimal hS isClosed_closure
  refine Subset.antisymm ?_ (hg.cont.mono h1).image_closure
  exact closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn (hg.cont.mono h1)).isClosed

theorem Gd.pt_V {g : SphereMap} (hg : Gd g) : g '' half = IGBlueprint.pt '' V g := by
  unfold half V
  rw [image_image, image_image]
  exact image_congr fun z hz => (hg.coe hz).2

/-- **The first step.** An arc between two pockets lies on the chord, the pockets are on different
sides, and the arc is seen on the opposite ray of each of them. -/
theorem two_pockets {f : SphereMap} (hf : Gd f) {c : Curve} (hG : N4_5I.Good c) {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord c) (hne : p.dom ≠ q.dom) {L : Set Sph} (hL : IsConnected L)
    (hn : L.Nontrivial) (h1 : L ⊆ f '' closure (onSphere p.dom)) (h2 : L ⊆ f '' closure (onSphere q.dom))
    (h3 : Disjoint L (f '' onSphere p.dom)) (h4 : Disjoint L (f '' onSphere q.dom)) :
    p.side ≠ q.side ∧ ∀ r : Pocket, (r = p ∨ r = q) → ∃ u v, u < v ∧ Icc u v ⊆ r.side.opp.ray ∧
      ∀ x ∈ Icc u v, f (r.chart (realPt x)) ∈ L := by
  have hs : c.Simple := hG.1
  have hc : N5_3Fin.Good c := ⟨hG.1, good_chord hG⟩
  have dcl : ∀ {r : Pocket}, r.ofChord c → closure (onSphere r.dom) ⊆ closure half := fun {r} hr =>
    closure_mono fun z hz => (N6_6Region.dom_in hr hz).1
  have hrc : Continuous c.run := N34_4.OfChordMeas.continuous_run c
  have hsub : ∀ {r : Pocket}, r.ofChord c → Icc r.first r.last ⊆ Icc 0 1 := fun {r} hr =>
    Icc_subset_Icc hr.1 hr.2.2.1
  have key : ∀ y ∈ L, ∃ t ∈ Icc p.first p.last ∩ Icc q.first q.last, f (c.run t) = y := by
    intro y hy
    obtain ⟨x, hx, ex⟩ := h1 hy
    obtain ⟨x', hx', ex'⟩ := h2 hy
    have e : x = x' := hf.inj (dcl hp hx) (dcl hq hx') (ex.trans ex'.symm)
    subst e
    rcases N6_6Region.closed_cases hp hx with h | h | ⟨t, ht, et⟩
    · exact (disjoint_left.1 h3 hy ⟨x, h, ex⟩).elim
    · have hb := MoT.S12G.base_of_closure hp hq h hx'
      exact (hne (N5_3Fin.dom_of_base hp hq h hb)).elim
    rcases N6_6Region.closed_cases hq hx' with h | h | ⟨t', ht', et'⟩
    · exact (disjoint_left.1 h4 hy ⟨x, h, ex⟩).elim
    · exact (disjoint_left.1 hq.2.2.2.2.2.2.1 h (et ▸ N9_8.run_mem_trace c t)).elim
    · have e : t = t' := hs (hsub hp ht) (hsub hq ht') (et.trans et'.symm)
      exact ⟨t, ⟨ht, e ▸ ht'⟩, by rw [et]; exact ex⟩
  have hrm : ∀ t ∈ Icc p.first p.last, c.run t ∈ closure half := fun t ht =>
    dcl hp (by
      have h5 := MoT.S12G.frontier_pocket hs hp
      have : c.run t ∈ frontier (onSphere p.dom) := by
        rw [h5]; exact Or.inl ⟨t, ht, rfl⟩
      exact frontier_subset_closure this)
  have hgc : ContinuousOn (fun t => f (c.run t)) (Icc p.first p.last) :=
    hf.cont.comp hrc.continuousOn hrm
  have hgi : InjOn (fun t => f (c.run t)) (Icc p.first p.last) := fun a ha b hb e =>
    hs (hsub hp ha) (hsub hp hb) (hf.inj (hrm a ha) (hrm b hb) e)
  have h5 := conn_pull isCompact_Icc hgc hgi hL fun y hy => by
    obtain ⟨t, ht, e⟩ := key y hy; exact ⟨t, ht.1, e⟩
  have h6 : (Icc p.first p.last ∩ (fun t => f (c.run t)) ⁻¹' L).Nontrivial := by
    obtain ⟨y, hy, y', hy', hne⟩ := hn
    obtain ⟨t, ht, e⟩ := key y hy
    obtain ⟨t', ht', e'⟩ := key y' hy'
    exact ⟨t, ⟨ht.1, show f (c.run t) ∈ L by rw [e]; exact hy⟩, t',
      ⟨ht'.1, show f (c.run t') ∈ L by rw [e']; exact hy'⟩, fun h => hne (by rw [← e, ← e', h])⟩
  obtain ⟨t₁, t₂, ht, hI⟩ := icc_of h5 h6
  have hIq : Icc t₁ t₂ ⊆ Icc q.first q.last := fun t h => by
    obtain ⟨t', ht', e⟩ := key _ (hI h).2
    have : t' = t := hgi ht'.1 (hI h).1 e
    exact this ▸ ht'.2
  have hIp : Icc t₁ t₂ ⊆ Icc p.first p.last := fun t h => (hI h).1
  have l1 := left_mem_Icc.2 ht.le
  have r1 := right_mem_Icc.2 ht.le
  refine ⟨fun hside => ?_, ?_⟩
  · rcases MoT.S12G.apart_pockets hc hp hq hside hne with h | h
    · linarith [(hIp r1).2, (hIq l1).1]
    · linarith [(hIq r1).2, (hIp l1).1]
  · have go : ∀ r : Pocket, r.ofChord c → Icc t₁ t₂ ⊆ Icc r.first r.last →
        ∃ u v, u < v ∧ Icc u v ⊆ r.side.opp.ray ∧ ∀ x ∈ Icc u v, f (r.chart (realPt x)) ∈ L := by
      intro r hr hIr
      set a := (2 * t₁ + t₂) / 3 with ha
      set b := (t₁ + 2 * t₂) / 3 with hb
      have hab : a < b := by rw [ha, hb]; linarith
      have hIab : Icc a b ⊆ Icc t₁ t₂ := Icc_subset_Icc (by rw [ha]; linarith) (by rw [hb]; linarith)
      have hIo : Icc a b ⊆ Ioo r.first r.last := fun t ht' =>
        ⟨by have := (hIr l1).1; have := ht'.1; rw [ha] at this; linarith,
          by have := (hIr r1).2; have := ht'.2; rw [hb] at this; linarith⟩
      have ho : c.run '' Icc a b ⊆ r.chart '' r.side.opp.physicalRay := by
        have e1 : r.chart '' r.side.opp.physicalRay = (r.arc c).openTrace := hr.2.2.2.2.2.2.2.1
        have e2 : (r.arc c).openTrace = c.run '' Ioo r.first r.last :=
          N15_1.openTrace_part' hs hr.1 hr.2.1 hr.2.2.1
        rw [e1, e2]; exact image_mono hIo
      obtain ⟨u, v, huv, h7, h8⟩ := arc_pull (gd_chart hr).1 hab hrc.continuousOn
        (hs.mono ((hIab.trans hIr).trans (hsub hr))) ho
      refine ⟨u, v, huv, h7, fun x hx => ?_⟩
      obtain ⟨t, ht', e⟩ := h8 x hx
      rw [← e]; exact (hI (hIab ht')).2
    rintro r (rfl | rfl)
    · exact go _ hp hIp
    · exact go _ hq hIq

end CriticalFK.P25
