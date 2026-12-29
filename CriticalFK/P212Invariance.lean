import CriticalFK.P212Image
import Mathlib.MeasureTheory.Function.Jacobian

/-! P212: conformal invariance of the two-valued sets of a field with constant mean, from their
uniqueness. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal Metric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- A closed connected set which contains the frontier, together with the outside, is connected. -/
theorem conn_union {S W : Set ℂ} (hS : IsClosed S) (hc : IsConnected S) (hW : IsOpen W)
    (hf : frontier W ⊆ S) : IsConnected (S ∪ Wᶜ) := by
  refine ⟨hc.1.mono subset_union_left, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (hS.union hW.isClosed_compl)]
  have key : ∀ u v : Set ℂ, IsClosed u → IsClosed v → S ∪ Wᶜ ⊆ u ∪ v → Disjoint u v → S ⊆ u →
      S ∪ Wᶜ ⊆ u := by
    intro u v hu hv huv hd hs
    have e : (S ∪ Wᶜ) ∩ v = (closure W)ᶜ ∩ uᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hxv⟩
        have hxu : x ∉ u := fun h => disjoint_left.1 hd h hxv
        have hxS : x ∉ S := fun h => hxu (hs h)
        have hxW : x ∉ W := hx.resolve_left hxS
        refine ⟨fun h => hxS (hf ?_), hxu⟩
        rw [frontier, hW.interior_eq]; exact ⟨h, hxW⟩
      · rintro ⟨hx, hxu⟩
        have h1 : x ∈ S ∪ Wᶜ := Or.inr fun h => hx (subset_closure h)
        exact ⟨h1, (huv h1).resolve_left hxu⟩
    have hcl : IsClopen ((S ∪ Wᶜ) ∩ v) := by
      refine ⟨(hS.union hW.isClosed_compl).inter hv, ?_⟩
      rw [e]; exact isClosed_closure.isOpen_compl.inter hu.isOpen_compl
    rcases isClopen_iff.1 hcl with h | h
    · intro x hx
      rcases huv hx with h1 | h1
      · exact h1
      · exact absurd (show x ∈ (S ∪ Wᶜ) ∩ v from ⟨hx, h1⟩) (by rw [h]; exact notMem_empty x)
    · obtain ⟨x, hx⟩ := hc.1
      have : x ∈ (S ∪ Wᶜ) ∩ v := by rw [h]; trivial
      exact absurd this.2 fun h => disjoint_left.1 hd (hs hx) h
  intro u v hu hv huv hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hS).1 hc.2 u v hu hv
    (subset_union_left.trans huv) hd with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm v u]) hd.symm h)

theorem valid_of {U : Window} {A : Layer} (h1 : frontier (points U) ⊆ A.trace)
    (h2 : A.trace ⊆ closure (points U)) : ValidLayer U A := by
  refine ⟨h1, h2, fun n hn => ?_, fun z hz => P202.exists_cell hz, fun n m hnm => ?_⟩
  · rw [P202.points_cell hn]; exact isConnected_connectedComponentIn_iff.2 hn.1
  · exact disjoint_left.2 fun z h1 h2 => hnm (P202.cell_unique h1 h2)

variable {f : ℂ → ℂ} {U : Window}

theorem inside_of_valid {A : Layer} (h : ValidLayer dWin A) : Inside A := by
  have h1 := h.1; have h2 := h.2.1
  rw [pD] at h1 h2; exact ⟨h1, h2⟩

theorem good_push (hf : JordanConformalMap f U) {m a b : ℝ} {A : Layer} (h : GoodL dWin m a b A) :
    GoodL U m a b (pushL f A) := by
  have hA := inside_of_valid h.1
  have ht := push_trace hf hA
  have hfr : frontier (points U) ⊆ (pushL f A).trace := by
    rw [ht, ← image_circle hf, ← frontier_D]; exact image_mono hA.1
  refine ⟨valid_of hfr ?_, ?_, ?_, fun n hn => ?_⟩
  · rw [ht, ← image_closure hf]; exact image_mono hA.2
  · have e : (pushL f A).trace ∩ points U ⊆ f '' (A.trace ∩ points dWin) := by
      rintro w ⟨h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := hf.2.2.2.1.surjOn h2
      exact ⟨z, ⟨(mem_push hf hA (subset_closure hz)).1 h1, by rwa [pD]⟩, rfl⟩
    refine measure_mono_null e (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ?_ h.2.1)
    exact ((conf hf).1.restrictScalars ℝ).mono inter_subset_right
  · refine conn_union (pushL f A).closed.isClosed ?_ U.isOpen hfr
    have h3 := h.2.2.1.image (fun z => f (retr z)) (cont_retr hf).continuousOn
    have e : (fun z => f (retr z)) '' (A.trace ∪ (points dWin)ᶜ) = (pushL f A).trace := by
      rw [image_union, ht]
      have e1 : (fun z => f (retr z)) '' A.trace = f '' A.trace :=
        image_congr fun z hz => by rw [retr_of_le (hA.2 hz)]
      rw [e1, union_eq_left, pD]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨retr z, hA.1 (by rw [frontier_D]; exact retr_of_ge hz), rfl⟩
    rwa [e] at h3
  · obtain ⟨k, hk, -, hl⟩ := cell_push hf hA hn
    rw [hl]; exact h.2.2.2 k hk

theorem lawC_push (hf : JordanConformalMap f U) {A : Layer} (hA : Inside A) (φ : Test U) :
    lawC dWin (confPushTest (conf_back hf) φ) A = lawC U φ (pushL f A) := by
  have h1 := integral_mul_confPushTest (conf_back hf) φ (layerMean dWin A)
  have h2 := Lib.N4_1.greenCov_subdomain_transport (conf_back hf) (D := points U \ (pushL f A).trace)
    (E := points dWin \ A.trace) sdiff_subset (P202.off_open _ _) (P202.off_open _ _)
    (back_off hf hA) φ φ
  unfold lawC
  rw [h1, h2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ points U
  · have h3 : back f x ∈ points dWin := (conf_back hf).2.mapsTo hx
    have := mean_push hf hA h3
    rw [back_right hf x hx] at this
    show layerMean dWin A (back f x) * φ x = layerMean U (pushL f A) x * φ x
    rw [this]
  · show _ * φ x = _ * φ x
    rw [test_zero φ hx, mul_zero, mul_zero]

/-- The image of a two-valued map is a two-valued map. -/
theorem push_map (hf : JordanConformalMap f U) (hD : ZBAdmissible dWin) (hU : ZBAdmissible U)
    {m a b : ℝ} {F : Fld dWin → Layer} (hF : TwoValuedMap dWin m a b F) :
    TwoValuedMap U m a b fun k => pushL f (F (pull (conf hf) k)) := by
  obtain ⟨ha, hc⟩ := map_spec hF
  have hG : Measurable fun k : Fld U => pushL f (F (pull (conf hf) k)) :=
    (measurable_pushL hf).comp (hF.1.comp (measurable_pull (conf hf)))
  have hinv : ∀ T : Fld dWin, pull (conf hf) (pull (conf_back hf) T) = T :=
    pull_pull (conf hf) (conf_back hf) (back_left hf)
  refine map_of hU hG ?_ fun B hB φ => ?_
  · filter_upwards [ae_pull (conf hf) hU ha] with k hk using good_push hf hk
  · have h := hc _ (measurable_pushL hf hB) (confPushTest (conf_back hf) φ)
    have hch : ∀ (q : Fld U → ℂ) (E : Set (Fld U)), MeasurableSet E →
        AEStronglyMeasurable q (gffLaw U fun _ => m) → ∫ T in E, q T ∂gffLaw U (fun _ => m) =
          ∫ T in pull (conf_back hf) ⁻¹' E, q (pull (conf_back hf) T) ∂gffLaw dWin (fun _ => m) :=
      fun q E hE hq => by
        conv_lhs => rw [← pull_law (conf_back hf) hD m]
        exact setIntegral_map hE (by rwa [pull_law (conf_back hf) hD m])
          (measurable_pull _).aemeasurable
    have hpre : pull (conf_back hf) ⁻¹' ((fun k : Fld U => pushL f (F (pull (conf hf) k))) ⁻¹' B) =
        F ⁻¹' (pushL f ⁻¹' B) := by
      ext T
      show pushL f (F (pull (conf hf) (pull (conf_back hf) T))) ∈ B ↔ _
      rw [hinv]; rfl
    rw [hch _ _ (hG hB) (meas_char φ).aestronglyMeasurable,
      hch (fun T => lawC U φ (pushL f (F (pull (conf hf) T)))) _
      (hG hB) ((aesm_lawC _ φ).comp_measurable hG), hpre]
    simp_rw [hinv]
    refine h.trans (integral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [ha] with T hT using lawC_push hf (inside_of_valid hT.1) φ

theorem dirichlet_disk : IsJordanWindow dWin → ZBAdmissible dWin := fun h =>
  P202.admissible_of_dirichlet (by
    obtain ⟨f, hf, _⟩ := h.1
    exact Or.inl ⟨⟨f, hf.1⟩, h.2⟩)

/-- **Conformal invariance.** For almost every field on `U` the trace on `U` is the image of the
trace on the disk. -/
theorem trace_push (h1 : U6_1a) (hf : JordanConformalMap f U) (hDd : IsDirichletDomain dWin)
    (hUd : IsDirichletDomain U) {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw U (fun _ => m), Inside (twoValued dWin m a b (pull (conf hf) k)) ∧
      (twoValued U m a b k).trace = (pushL f (twoValued dWin m a b (pull (conf hf) k))).trace := by
  have hF := (h1.2.1 dWin hDd m a b ha hb hab).1
  have hU := P202.admissible_of_dirichlet hUd
  have hG := push_map hf (P202.admissible_of_dirichlet hDd) hU hF
  have h := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable
    ((h1.2.1 U hUd m a b ha hb hab).2 _ hG.2)
  filter_upwards [h, ae_pull (conf hf) hU (map_spec hF).1] with k hk hi
  exact ⟨inside_of_valid hi.1, hk.1.symm⟩

end CriticalFK.P212
