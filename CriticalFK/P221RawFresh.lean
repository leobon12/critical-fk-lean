import CriticalFK.P221RawPast

/-! Freshness and valid layers throughout the unstopped hierarchy in a
bounded conformal domain. This includes the layers used when S11 restarts
at a terminal caller. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint LQGMetric
open scoped Classical
namespace CriticalFK.P221
open S10 P211

variable {U : Window} {c : ℝ}

theorem raw_fresh_zero (hU : ZBAdmissible U) (hne : (points U).Nonempty) :
    FreshId (gffLaw U fun _ => c * heightGap) (rawPast U c 0) id
      (fun a : Gen 0 => rawAlive U c a.val)
      (fun a => rawDom U c a.val) (fun a => rawMean U c a.val) := by
  have hP := P202.isProbability_gff hU (c * heightGap)
  intro m a ha E hE φ hφ
  rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
  · simp
  have ha0 : ∀ i, (a i).val = [] := fun i => List.length_eq_zero_iff.mp (a i).property
  have hs : Subsingleton (Fin m) := ⟨fun x y => ha (Subtype.ext ((ha0 x).trans (ha0 y).symm))⟩
  simp only [ha0, rawDom, rawMean, rawAlive, mem_ofPred_eq, sweepNode, List.foldl_nil,
    rootNode, hne, ite_true, Measure.restrict_univ, integral_const, probReal_univ, one_smul, id]
  rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨k⟩⟩
  · simp [charG_eq, cis]
  · have he : (Finset.univ : Finset (Fin m)) = {k} := by
      ext x; simp [Subsingleton.elim x k]
    simp only [he, Finset.sum_singleton]
    exact char_const hU _ _

theorem raw_gen_all (hs : TwoValuedFamilySpec twoValuedFamily)
    (hU : DW U) (hne : (points U).Nonempty) (n : ℕ) :
    FreshId (gffLaw U fun _ => c * heightGap) (rawPast U c n) id
      (fun a : Gen n => rawAlive U c a.val)
      (fun a => rawDom U c a.val) (fun a => rawMean U c a.val) ∧
    (∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a : Gen n,
      h ∈ rawAlive U c a.val → DW (rawDom U c a.val h)) := by
  have hUa := P202.admissible_of_dirichlet hU.1
  have hP := P202.isProbability_gff hUa (c * heightGap)
  have hSB := LQGMetric.standardBorelSpace_distOn U
  have hgap : 2 * heightGap ≤ heightGap + heightGap := by linarith
  induction n with
  | zero =>
    refine ⟨raw_fresh_zero hUa hne, ae_of_all _ fun h a ha => ?_⟩
    have ha0 : a.val = [] := List.length_eq_zero_iff.mp a.property
    simpa [ha0, rawDom, rawAlive, sweepNode, rootNode, hne] using hU
  | succ n ih =>
    obtain ⟨hF, hD⟩ := ih
    have hpast := raw_past_gen (U := U) (c := c) hs n
    have hrec := raw_rec_gen (U := U) (c := c) hs n
    choose par num hpn using P211.succ_split n
    constructor
    · refine fresh_next measurable_id hUa hpast hF hrec ?_ par num
        (fun a b hab => ?_) fun a h hh => ?_
      · filter_upwards [hD] with h hh a ha
        exact hs.1 _ (hh a ha).1 _ _ _ heightGap_pos heightGap_pos hgap
      · refine Subtype.ext ?_
        have h1 : par a = par b := congrArg Prod.fst hab
        have h2 : num a = num b := congrArg Prod.snd hab
        rw [hpn a, hpn b, h1, h2]
      · rw [hpn a] at hh
        obtain ⟨h1, h2⟩ := raw_succ_data hh
        exact ⟨(mem_rawAlive_succ.mp hh).1,
          by rw [hpn a]; exact h1, by rw [hpn a]; exact h2⟩
    · have hG := good_nodes hs heightGap_pos heightGap_pos hgap
        measurable_id hUa hpast hF hD
      filter_upwards [hG, hD] with h h1 h2 a ha
      rw [hpn a] at ha ⊢
      have h3 := mem_rawAlive_succ.mp ha
      rw [(raw_succ_data ha).1]
      have h4 := h1 (par a) h3.1
      have h5 := (rawLayer_eq h3.1).symm
      simp only [id] at h4
      rw [h5] at h4
      exact h4.dw (h2 (par a) h3.1).2 h3.2

/-- The conclusion is about actual raw node data, with no stopping flag
among the premises. The named family specification remains explicit. -/
theorem raw_nodes_good (hs : TwoValuedFamilySpec twoValuedFamily)
    (hU : DW U) (hne : (points U).Nonempty) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a : List ℕ,
      (points (sweepNode U c h a).domain).Nonempty →
      DW (sweepNode U c h a).domain ∧
        Good (sweepNode U c h a).domain
          (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
            (sweepNode U c h a).field)
          ((sweepNode U c h a).mean * heightGap) heightGap heightGap := by
  have hUa := P202.admissible_of_dirichlet hU.1
  have hP := P202.isProbability_gff hUa (c * heightGap)
  have hSB := LQGMetric.standardBorelSpace_distOn U
  have hgap : 2 * heightGap ≤ heightGap + heightGap := by linarith
  have hall : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, ∀ a : Gen n,
      h ∈ rawAlive U c a.val →
        DW (rawDom U c a.val h) ∧
          Good (rawDom U c a.val h) (rawLayer U c a.val h)
            (rawMean U c a.val h) heightGap heightGap := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨hF, hD⟩ := raw_gen_all (c := c) hs hU hne n
    have hG := good_nodes hs heightGap_pos heightGap_pos hgap
      measurable_id hUa (raw_past_gen hs n) hF hD
    filter_upwards [hG, hD] with h h1 h2 a ha
    refine ⟨h2 a ha, ?_⟩
    rw [rawLayer_eq ha]
    exact h1 a ha
  filter_upwards [hall] with h hh a ha
  have hm : h ∈ rawAlive U c a := ha
  simpa only [rawDom, rawLayer, rawMean, ite_eq_left hm] using
    hh a.length ⟨a, rfl⟩ hm

end CriticalFK.P221
