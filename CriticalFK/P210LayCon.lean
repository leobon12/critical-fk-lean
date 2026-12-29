import CriticalFK.P210LayMap

/-! P210 (Lemma 6.5): the trace of the layer of a good tree, with the outside, is connected. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10

theorem compl_conn {U : Window} (hU : IsJordanWindow U) : IsConnected (points U)ᶜ := by
  obtain ⟨f, hf⟩ := P214.exists_jordanMap hU
  have hfr : IsConnected (frontier (points U)) := by
    rw [← P214.rim_image hf]
    refine (isConnected_sphere ?_ 0 zero_le_one).image f ((P214.contc hf).mono Metric.sphere_subset_closedBall)
    rw [Complex.rank_real_complex]; norm_num
  obtain ⟨x, hx⟩ := hfr.nonempty
  have h5 : x ∈ closure (points U) \ points U := U.isOpen.frontier_eq ▸ hx
  exact ⟨⟨x, h5.2⟩, N8_2Jordan.isPreconnected_compl U.isOpen hfr.isPreconnected⟩

/-- Points of the closed domain are finite. -/
theorem fin_pt {U : Window} (hU : IsJordanWindow U) {v : Sph} (hv : v ∈ closure (onSphere U)) : pt (value v) = v ∧ v ≠ pole := by
  have h2 : closure (onSphere U) ⊆ pt '' closure (points U) :=
    closure_minimal (image_mono subset_closure) (hU.2.isCompact_closure.image OnePoint.continuous_coe).isClosed
  obtain ⟨u, -, rfl⟩ := h2 hv
  exact ⟨rfl, OnePoint.coe_ne_infty u⟩

theorem value_cont : ContinuousOn value {p : Sph | p ≠ pole} := fun p hp => by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (f := (OnePoint.some : ℂ → Sph)) (g := value)).1 ?_
    exact continuousAt_id

variable {U : Window} (hU : IsJordanWindow U) (c : ℝ) (e : Ends U) {z : Cvs} (hz : z ∈ SA)
include hU hz

theorem lay_conn (h : Nice z) : IsConnected ((lay c (e, z)).trace ∪ (points U)ᶜ) := by
  have hF := SA_fine hz
  have hs := (fe_strip hU e)
  have hcl : MapsTo (Fe e) (closure half) (closure (onSphere U)) := by
    have := hs.1.1.1.2.2.1.mapsTo.closure_of_continuousOn hs.1.1.2
    exact this
  have hin : ∀ {v}, v ∈ closure half → (Fe e v ∈ onSphere U ↔ v ∈ half) := fun {v} hv => by
    constructor
    · intro h1
      rw [← hs.1.1.1.2.2.1.image_eq] at h1
      obtain ⟨w, hw, e1⟩ := h1
      exact hs.2 (subset_closure hw) hv e1 ▸ hw
    · exact fun h1 => hs.1.1.1.2.2.1.mapsTo h1
  let η : (n : ℕ) → Idx n → ℝ → ℂ := fun n i t => value (Fe e (ncv z n i t))
  let I : Type := {q : (Σ n, Idx n) × ℝ × ℝ // ok z q.1.1 q.1.2 ∧ (ty q.1.1 q.1.2).live ∧ Exc half (ncv z q.1.1 q.1.2) q.2.1 q.2.2}
  let B : Set ℂ := (points U)ᶜ ∪ ⋃ q : I, η q.1.1.1 q.1.1.2 '' Icc q.1.2.1 q.1.2.2
  have hpt : ∀ {n : ℕ} {i : Idx n}, ok z n i → (ty n i).live → ∀ t, pt (η n i t) = Fe e (ncv z n i t) := fun hi hl t =>
    (fin_pt hU (hcl (ncv_cl h hi hl t))).1
  have hηU : ∀ {n : ℕ} {i : Idx n}, ok z n i → (ty n i).live → ∀ t, η n i t ∈ points U ↔ ncv z n i t ∈ half := fun {n i} hi hl t => by
    rw [← hin (ncv_cl h hi hl t), ← hpt hi hl t]
    exact ⟨mem_image_of_mem _, fun ⟨u, hu, e1⟩ => OnePoint.coe_injective e1 ▸ hu⟩
  have hηc : ∀ {n : ℕ} {i : Idx n}, ok z n i → (ty n i).live → Continuous (η n i) := fun hi hl =>
    value_cont.comp_continuous (hs.1.1.2.comp_continuous (ncv_cont h hi hl) (ncv_cl h hi hl)) fun t => (fin_pt hU (hcl (ncv_cl h hi hl t))).2
  have hBc : IsPreconnected B := by
    have hC := compl_conn hU
    obtain ⟨x0, hx0⟩ := hC.nonempty
    have h1 : B = ⋃ q : Option I, ((points U)ᶜ ∪ (match q with | none => ∅ | some q => η q.1.1.1 q.1.1.2 '' Icc q.1.2.1 q.1.2.2)) := by
      ext x
      simp only [B, mem_union, mem_iUnion]
      constructor
      · rintro (h1 | ⟨q, hq⟩)
        · exact ⟨none, Or.inl h1⟩
        · exact ⟨some q, Or.inr hq⟩
      · rintro ⟨q, h1 | h1⟩
        · exact Or.inl h1
        · cases q with
          | none => exact absurd h1 (notMem_empty _)
          | some q => exact Or.inr ⟨q, h1⟩
    rw [h1]
    refine isPreconnected_iUnion ⟨x0, mem_iInter.2 fun q => Or.inl hx0⟩ fun q => ?_
    cases q with
    | none => simpa using hC.isPreconnected
    | some q =>
      obtain ⟨⟨⟨n, i⟩, a, b⟩, hi, hl, he⟩ := q
      refine hC.isPreconnected.union (η n i a) ?_ ⟨a, ⟨le_rfl, he.lt.le⟩, rfl⟩ (isPreconnected_Icc.image _ (hηc hi hl).continuousOn)
      exact fun h2 => he.left ((hηU hi hl a).1 h2)
  have hT : (lay c (e, z)).trace ∪ (points U)ᶜ = (wn e z)ᶜ := by
    rw [lay_trace hU c e hz]
    ext x
    constructor
    · rintro (h1 | h1)
      · exact h1.2
      · exact fun h2 => h1 (wn_sub hU e hF h2)
    · intro h1
      by_cases h2 : x ∈ points U
      · exact Or.inl ⟨subset_closure h2, h1⟩
      · exact Or.inr h2
  have hB1 : B ⊆ (wn e z)ᶜ := by
    refine union_subset (compl_subset_compl.2 (wn_sub hU e hF)) (iUnion_subset ?_)
    rintro ⟨⟨⟨n, i⟩, a, b⟩, hi, hl, he⟩ _ ⟨t, ht, rfl⟩ ⟨w, hw, h1⟩
    refine ncv_off h hi hl ⟨he.pos.trans ht.1, ht.2.trans he.le⟩ (t := t) ⟨w, hw, ?_⟩
    refine hs.2 (subset_closure (mem_image_of_mem _ (cls_sub hF hw))) (ncv_cl h hi hl t) ?_
    have h3 : Fe e (pt w) ∈ onSphere U := hs.1.1.1.2.2.1.mapsTo (mem_image_of_mem _ (cls_sub hF hw))
    rw [← hpt hi hl t, ← (fin_pt hU (subset_closure h3)).1]
    exact congrArg pt h1
  have hB2 : (wn e z)ᶜ ⊆ closure B := fun x hx => by
    by_cases hxU : x ∈ points U
    swap
    · exact subset_closure (Or.inl hxU)
    refine mem_closure_iff.2 fun N hN hxN => ?_
    have hv := ge_mem hU e hxU
    have hO : IsOpen (half ∩ Fe e ⁻¹' (pt '' (N ∩ points U))) :=
      (hs.1.1.2.mono subset_closure).isOpen_inter_preimage half_open (OnePoint.isOpenMap_coe _ (hN.inter U.isOpen))
    have hx2 : Fe e (pt (Ge e x)) = pt x := by
      have h3 : Fe e (pt (Ge e x)) ∈ onSphere U := hs.1.1.1.2.2.1.mapsTo (mem_image_of_mem _ hv)
      rw [← (fin_pt hU (subset_closure h3)).1]
      exact congrArg pt (fe_ge hU e hxU)
    obtain ⟨n, i, hi, hl, a, b, he, t, ht, htN⟩ := dense_arcs h (w := pt (Ge e x)) (mem_image_of_mem _ hv)
      (by rintro ⟨w, hw, h1⟩; exact hx ⟨w, hw, by rw [OnePoint.coe_injective h1]; exact fe_ge hU e hxU⟩) hO
      ⟨mem_image_of_mem _ hv, by show Fe e (pt (Ge e x)) ∈ pt '' (N ∩ points U); rw [hx2]; exact ⟨x, ⟨hxN, hxU⟩, rfl⟩⟩
    obtain ⟨u, hu, h4⟩ := htN.2
    refine ⟨η n i t, ?_, Or.inr (mem_iUnion.2 ⟨⟨⟨⟨n, i⟩, a, b⟩, hi, hl, he⟩, t, Ioo_subset_Icc_self ht, rfl⟩)⟩
    have h5 : pt u = pt (η n i t) := h4.trans (hpt hi hl t).symm
    rw [← OnePoint.coe_injective h5]; exact hu.1
  rw [hT]
  obtain ⟨x0, hx0⟩ := (compl_conn hU).nonempty
  exact ⟨⟨x0, fun h => hx0 (wn_sub hU e hF h)⟩, hBc.subset_closure hB1 hB2⟩

end CriticalFK.P210
