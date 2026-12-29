import CriticalFK.P211Sweep
import CriticalFK.S10StatementsWalls

/-! P211: `SweepFresh` for all generations, and the labels at all nodes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

variable {U : Window} {c : ℝ}

theorem dw_of_jordan {U : Window} (hU : IsJordanWindow U) : DW U := by
  obtain ⟨⟨f, hf, -⟩, hb⟩ := hU
  exact ⟨Or.inl ⟨⟨f, hf.1⟩, hb⟩, hb⟩

theorem alv_nil : alv U c [] = univ := by ext h; simp [alv, sweepNode, rootNode]

theorem dom_nil (h : Fld U) : dom U c [] h = U := by
  rw [dom, ite_eq_left (alv_nil (U := U) (c := c) ▸ mem_univ h)]; rfl

theorem men_nil (h : Fld U) : men U c [] h = c * heightGap := by
  rw [men, ite_eq_left (alv_nil (U := U) (c := c) ▸ mem_univ h)]; rfl

/-- The identity before any revealing. -/
theorem fresh_zero (hU : ZBAdmissible U) : FreshId (gffLaw U fun _ => c * heightGap) (pst U c 0) id
    (fun a : Gen 0 => alv U c a.1) (fun a => dom U c a.1) (fun a => men U c a.1) := by
  have hP := P202.isProbability_gff hU (c * heightGap)
  intro m a ha E hE φ hφ
  rcases MeasurableSpace.measurableSet_bot_iff.1 hE with rfl | rfl
  · simp
  have ha0 : ∀ i, (a i).1 = [] := fun i => List.length_eq_zero_iff.1 (a i).2
  have hs : Subsingleton (Fin m) := ⟨fun x y => ha (Subtype.ext ((ha0 x).trans (ha0 y).symm))⟩
  simp only [ha0, dom_nil, men_nil, Measure.restrict_univ, integral_const, probReal_univ, one_smul, id]
  rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨k⟩⟩
  · simp [charG_eq, cis]
  · have e : (Finset.univ : Finset (Fin m)) = {k} := by ext x; simp [Subsingleton.elim x k]
    simp only [e, Finset.sum_singleton]
    exact char_const hU _ _

theorem succ_split (n : ℕ) (a : Gen (n + 1)) : ∃ b : Gen n, ∃ i : ℕ, a.1 = b.1 ++ [i] := by
  rcases List.eq_nil_or_concat a.1 with h | ⟨b, i, h⟩
  · have := a.2; simp [h] at this
  · have h' : a.1 = b ++ [i] := by simpa using h
    refine ⟨⟨b, ?_⟩, i, h'⟩
    have := a.2; rw [h'] at this; simpa using this

/-- Freshness and disks at every generation. -/
theorem gen_all (hs : TwoValuedFamilySpec twoValuedFamily) (hU : DW U) (n : ℕ) :
    FreshId (gffLaw U fun _ => c * heightGap) (pst U c n) id
      (fun a : Gen n => alv U c a.1) (fun a => dom U c a.1) (fun a => men U c a.1) ∧
    (∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a : Gen n, h ∈ alv U c a.1 → DW (dom U c a.1 h)) := by
  have hUa := P202.admissible_of_dirichlet hU.1
  have hP := P202.isProbability_gff hUa (c * heightGap)
  have hSB := LQGMetric.standardBorelSpace_distOn U
  have hgap : 2 * heightGap ≤ heightGap + heightGap := by linarith
  induction n with
  | zero =>
    refine ⟨fresh_zero hUa, ae_of_all _ fun h a _ => ?_⟩
    have ha0 : a.1 = [] := List.length_eq_zero_iff.1 a.2
    rw [ha0, dom_nil]; exact hU
  | succ n ih =>
    obtain ⟨hF, hD⟩ := ih
    have hpast := past_gen (U := U) (c := c) hs n
    have hrec := rec_gen (U := U) (c := c) hs n
    choose par num hpn using succ_split n
    constructor
    · refine fresh_next measurable_id hUa hpast hF hrec ?_ par num (fun a b hab => ?_) fun a h hh => ?_
      · filter_upwards [hD] with h hh a ha
        exact hs.1 _ (hh a ha).1 _ _ _ gap_pos gap_pos hgap
      · refine Subtype.ext ?_
        have h1 : par a = par b := congrArg Prod.fst hab
        have h2 : num a = num b := congrArg Prod.snd hab
        rw [hpn a, hpn b, h1, h2]
      · rw [hpn a] at hh
        obtain ⟨h1, h2⟩ := succ_data hh
        exact ⟨(mem_alv_succ.1 hh).1, by rw [hpn a]; exact h1, by rw [hpn a]; exact h2⟩
    · have hG := good_nodes hs gap_pos gap_pos hgap measurable_id hUa hpast hF hD
      filter_upwards [hG, hD] with h h1 h2 a ha
      rw [hpn a] at ha ⊢
      have h3 := mem_alv_succ.1 ha
      rw [(succ_data ha).1]
      have h4 := h1 (par a) h3.1
      have h5 := (rec_eq h3.1).symm
      simp only [id] at h4
      rw [h5] at h4
      exact h4.dw (h2 (par a) h3.1).2 h3.2.1

/-- Every active node of the sweep is a bounded conformal disk with a good half-layer. -/
theorem nodes_good (hs : TwoValuedFamilySpec twoValuedFamily) (hU : DW U) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ a : List ℕ, h ∈ alv U c a →
      DW (dom U c a h) ∧ Good (dom U c a h) (rec' U c a h) (men U c a h) heightGap heightGap := by
  have hUa := P202.admissible_of_dirichlet hU.1
  have hP := P202.isProbability_gff hUa (c * heightGap)
  have hSB := LQGMetric.standardBorelSpace_distOn U
  have hgap : 2 * heightGap ≤ heightGap + heightGap := by linarith
  have h1 : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, ∀ a : Gen n, h ∈ alv U c a.1 →
      DW (dom U c a.1 h) ∧ Good (dom U c a.1 h) (rec' U c a.1 h) (men U c a.1 h) heightGap heightGap := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨hF, hD⟩ := gen_all (c := c) hs hU n
    have hG := good_nodes hs gap_pos gap_pos hgap measurable_id hUa (past_gen hs n) hF hD
    filter_upwards [hG, hD] with h h1 h2 a ha
    refine ⟨h2 a ha, ?_⟩
    rw [rec_eq ha]; exact h1 a ha
  filter_upwards [h1] with h hh a ha using hh a.length ⟨a, rfl⟩ ha

theorem sweepPast_le (n : ℕ) : sweepPast U c n ≤ pst U c n := by
  rw [sweepPast, ← measurable_iff_comap_le]
  refine @measurable_pi_iff _ _ _ (pst U c n) _ _ |>.2 fun a => ?_
  by_cases ha : a.length < n
  · have e : (fun h : Fld U => if a.length < n ∧ (sweepNode U c h a).active = true then
        halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean (sweepNode U c h a).field else emptyLayer) =
        rec' U c a := by
      funext h
      have : (a.length < n ∧ (sweepNode U c h a).active = true) ↔ h ∈ alv U c a := by
        refine ⟨fun hh => ⟨?_, hh.2⟩, fun hh => ⟨ha, hh.2⟩⟩
        rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
        · subst h0; rfl
        · have h0' : a = b ++ [i] := by simpa using h0
          have h1 := hh.2
          rw [h0', P214.sweepNode_append_singleton] at h1 ⊢
          simp only [nextHalf, decide_eq_true_eq] at h1 ⊢
          exact h1.1
      by_cases hh : h ∈ alv U c a
      · rw [ite_eq_left (this.2 hh), rec', ite_eq_left hh]
      · rw [ite_eq_right (fun hc => hh (this.1 hc)), rec', ite_eq_right hh]
    rw [e]
    have h1 := meas_nextPast (pst U c a.length) (fun b : Gen a.length => rec' U c b.1) ⟨a, rfl⟩
    exact fun B hB => pst_mono (U := U) (c := c) (Nat.succ_le_of_lt ha) _ (h1 hB)
  · have e : (fun h : Fld U => if a.length < n ∧ (sweepNode U c h a).active = true then
        halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean (sweepNode U c h a).field else emptyLayer) =
        fun _ => emptyLayer := by
      funext h; exact ite_eq_right fun hc => ha hc.1
    rw [e]; exact measurable_const

theorem sweepFresh_of (hs : TwoValuedFamilySpec twoValuedFamily) (hU : DW U) (n : ℕ) : SweepFresh U c n := by
  intro m a ha hl E hE φ hφ
  have hE' : MeasurableSet[pst U c n] E := sweepPast_le n _ hE
  have h1 := (gen_all (c := c) hs hU n).1 m (fun i => ⟨a i, hl i⟩) (fun x y h => ha (congrArg Subtype.val h)) E hE' φ
    fun h hh i => by
      have h2 := hφ h hh i
      have h3 : h ∈ alv U c (a i) := ⟨h2.1, h2.2.1⟩
      refine ⟨h3, ?_⟩
      show _ ⊆ points (dom U c (a i) h)
      rw [dom, ite_eq_left h3]; exact h2.2.2
  refine h1.trans (setIntegral_congr_fun (pst_le hs n _ hE') fun h hh => ?_)
  have h3 : ∀ i, h ∈ alv U c (a i) := fun i => ⟨(hφ h hh i).1, (hφ h hh i).2.1⟩
  simp only [dom, men, h3, ite_true]

end CriticalFK.P211
