import CriticalFK.P1096Plan
import CriticalFK.P1150Sample
import CriticalFK.P1150Shift
import CriticalFK.P801Witness

/-! A positive arc event yields a marked random parent on a standard Borel
space with a countably generated record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801 P1096

/-- Every active cell has a bounded Jordan domain; the root is one only by assumption. -/
theorem ae_jordan_cell (hF : S43.U6_1a) {V : Window} (hV : S43.BoundedDisk V) (d : ℝ) (t : Address)
    (h0 : t = [] → JordanDisk (onSphere V)) :
    ∀ᵐ k ∂gffLaw V (fun _ => d), (diskHierarchy V d k).active t →
      Bornology.IsBounded (points (nodeWindow (diskHierarchy V d k) t)) ∧
      JordanDisk (onSphere (nodeWindow (diskHierarchy V d k) t)) := by
  filter_upwards [P38.s43_ae_node_boundedDisk hF hV d, P38.s43_ae_node_jordanTrace hF hV d]
    with k hb hj ha
  have ha' : P38.ActiveNode V d k t := by
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq, P38.s43_activeNode] using ha
  have he : nodeWindow (diskHierarchy V d k) t = (P38.nodeState V d k t).1 := by
    simp only [nodeWindow, Hierarchy.state, diskHierarchy, P38.s43_nodeState]
  rw [he]
  refine ⟨(hb t ha').2, ?_⟩
  by_cases ht : t = []
  · subst ht
    exact h0 rfl
  · exact jordanDisk_of_trace (hb t ha') (hj ⟨t, ht, ha'⟩)

theorem jordan_of_arc {Q E : Set ST3.Sphere} (h : ProperBoundaryComponent Q E) : JordanDisk E := by
  obtain ⟨f, h1, h2, _⟩ := h
  exact ⟨f, h1, h2⟩

theorem nonempty_of_arc {Q : Window} {E : Set ST3.Sphere}
    (h : ProperBoundaryComponent (onSphere Q) E) : (points Q).Nonempty := by
  obtain ⟨f, _, _, I, _, _, ⟨x, hx⟩, _, hQ, _⟩ := h
  obtain ⟨z, hz, _⟩ := hQ x hx
  exact ⟨z, hz⟩

theorem Gap1_of : CriticalFK.P1096.Gap1 := by
  intro hF _ hb hn
  unfold CrosscutExclusion at hn
  push Not at hn
  obtain ⟨Ω, 𝒢, 𝒦, flags, mΩ, P, U, V, O, hU, hV, c, d, h, k, T, R, G, hp, hne⟩ := hn
  obtain ⟨s, t, j, b, hpos⟩ := exists_positive_badEvent hF hb 𝒢 𝒦 flags P U V O hU hV c d h k T R G
    hp (by push Not; exact hne)
  have hpr := hp.probability
  have hT := P1019.ae_fullGibbs_sample hF hp.left
  have hR := P1019.ae_fullGibbs_sample hF hp.right
  have hhl := P1019.fullGibbs_field_law hF hp.left
  have hkl := P1019.fullGibbs_field_law hF hp.right
  have hh : Measurable h := hp.left.1
  have hk : Measurable k := hp.right.1
  -- one good sample supplies the deterministic facts
  obtain ⟨ω₀, hω, hT₀, hR₀⟩ : ∃ ω, ω ∈ badEvent U V O h k T R G s t j b ∧
      T ω = diskHierarchy U c (h ω) ∧ R ω = diskHierarchy V d (k ω) := by
    by_contra hno
    refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hT, hR] with ω h1 h2 h3
    exact hno ⟨ω, h3, h1, h2⟩
  obtain ⟨⟨_, _, _, hQO, _⟩, a, _, _, harc, _⟩ := hω
  have hOU : O ≤ U := a.left_le
  have hOV : O ≤ V := a.right_le
  have hOb : Bornology.IsBounded (points O) := hU.2.subset hOU
  have hOn : (points O).Nonempty := (nonempty_of_arc harc).mono hQO
  have hroot : t = [] → JordanDisk (onSphere V) := by
    rintro rfl
    have := jordan_of_arc harc
    rw [hR₀] at this
    exact this
  -- the success event with a prescribed shift
  let A : Set Ω := G ∩ {ω | (h ω, k ω) ∈ shiftSet U V O j}
  have hA : MeasurableSet A := (hp.flags_le _ hp.success).inter
    ((hh.prodMk hk) (measurableSet_aligned U V O hOU hOV _))
  obtain ⟨F, hFm, ⟨S, hS, hSA⟩, hm⟩ := reduce_markov hOU hOb hh hk hp.flags_le hp.success hp.markov
    hA inter_subset_left (shift_read hOU hOV hOb hOn hp.aligned j)
  rw [← hSA] at hm
  have hal : ∀ ω, F ω ∈ S → restrictField O (k ω) =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O (h ω)) := by
    intro ω hω
    have : ω ∈ A := by rw [← hSA]; exact hω
    exact this.2
  have hq := push_admissible hF hh hk hhl hkl hFm hS hOU hOV j hal hm
  have hψ : Measurable fun ω => ((h ω, k ω, F ω) : Code U V) := hh.prodMk (hk.prodMk hFm)
  have hq1 : (P.map fun ω => ((h ω, k ω, F ω) : Code U V)).map (fun x => x.1) =
      gffLaw U (fun _ => c) := by rw [Measure.map_map measurable_fst hψ]; exact hhl
  have hq2 : (P.map fun ω => ((h ω, k ω, F ω) : Code U V)).map (fun x => x.2.1) =
      gffLaw V (fun _ => d) := by
    have m2 : Measurable fun x : Code U V => x.2.1 := measurable_fst.comp measurable_snd
    rw [Measure.map_map m2 hψ]; exact hkl
  have hJ := ae_jordan_cell hF hV d t hroot
  have hJ' := hJ
  rw [← hq2] at hJ
  refine exists_sample hU hV hOU hOV hb _ S hS hq hq1 s t j b
    (push_aligned hh hk hFm hS hOU hOV j hal)
    (ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable hJ) ?_
  refine lt_of_lt_of_le (hpos.trans_le (measure_mono_ae ?_)) (Measure.le_map_apply hψ.aemeasurable _)
  rw [← hkl] at hJ'
  filter_upwards [hT, hR, ae_of_ae_map hk.aemeasurable hJ'] with ω h1 h2 h3 hω
  obtain ⟨⟨hG, hs, ht, hso, hto⟩, a, haj, hgap, harc, hnot⟩ := hω
  rw [h1] at hs hso hgap harc hnot
  rw [h2] at ht hto hgap harc hnot
  obtain ⟨h4, h5⟩ := h3 ht
  have hAω : ω ∈ A := by
    refine ⟨hG, ?_⟩
    have := a.eq
    rw [haj] at this
    exact this
  have hSω : F ω ∈ S := by rw [← hSA] at hAω; exact hAω
  refine ⟨⟨hSω, hs, ht, hso, hto⟩, (arcBorel_iff h4 h5).2 harc, hnot, ?_⟩
  rw [← haj]
  exact hgap

#print axioms Gap1_of

end CriticalFK.P1150
