import CriticalFK.P124Wit
import IGBlueprint.Lib.N2_3Restrict

/-! P124, part 6. The measurable local family: the glued metric computed from countably many small
balls, on an exhaustion of `U` by compact sets. -/

noncomputable section
open Set Filter Topology MeasureTheory LQGMetric PositiveQMetric IGBlueprint
open scoped ENNReal Classical
open AllChargeCovariance AllChargeCovariance.Plane
namespace CriticalFK.P124

variable {G : LocalFun} {U V : Window} {k : Fld U}

def q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ

/-- The balls with centers in the dense set and radius `1/(l+1)`. -/
def bw (b : ℕ × ℕ) : Window := ⟨Metric.ball (q b.1) (1 / ((b.2 : ℝ) + 1)), Metric.isOpen_ball⟩

instance (U : Window) : LocallyCompactSpace (points U) := U.isOpen.locallyCompactSpace

def ex (U : Window) : CompactExhaustion (points U) := CompactExhaustion.choice _
def Kc (U : Window) (m : ℕ) : Set ℂ := Subtype.val '' ex U m

theorem Kc_sub (U : Window) (m : ℕ) : Kc U m ⊆ points U := by rintro _ ⟨x, -, rfl⟩; exact x.2
theorem Kc_compact (U : Window) (m : ℕ) : IsCompact (Kc U m) := ((ex U).isCompact m).image continuous_subtype_val

/-- The balls in use. -/
def Use (U : Window) (m n : ℕ) (b : ℕ × ℕ) : Prop := points (bw b) ⊆ Kc U m ∧ n ≤ b.2

def step (G : LocalFun) {U : Window} (k : Fld U) (m n : ℕ) (b : ℕ × ℕ) (x y : ℂ) : ℝ≥0∞ :=
  if Use U m n b ∧ x ∈ points (bw b) ∧ y ∈ points (bw b) then G (bw b) (restrictField (bw b) k) x y else ∞

/-- **The family.** -/
def Fam (G : LocalFun) (U : Window) (k : Fld U) (x y : ℂ) : ℝ≥0∞ := ⨅ m, ⨆ n, chInf q (step G k m n) x y

theorem measurable_Fam (hG : ∀ U, Measurable (G U)) (U : Window) : Measurable (Fam G U) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  refine Measurable.iInf fun m => Measurable.iSup fun n => measurable_chInf (fun b x y => ?_) x y
  by_cases h : Use U m n b ∧ x ∈ points (bw b) ∧ y ∈ points (bw b)
  · simp only [step, ite_eq_left h]
    have h1 := (hG (bw b)).comp (Lib.N2_3R.measurable_restrictField (h.1.1.trans (Kc_sub U m) : bw b ≤ U))
    exact measurable_pi_iff.1 (measurable_pi_iff.1 h1 x) y
  · simp only [step, ite_eq_right h]
    exact measurable_const

/-- Every point of an open set lies in a small ball of the list inside this set. -/
theorem exists_bw {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) (n : ℕ) : ∃ b : ℕ × ℕ, n ≤ b.2 ∧ z ∈ points (bw b) ∧ points (bw b) ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨l₀, hl₀⟩ := exists_nat_one_div_lt (half_pos hε)
  let l := max l₀ n
  have hl : 1 / ((l : ℝ) + 1) < ε / 2 := lt_of_le_of_lt (by
    have : (l₀ : ℝ) ≤ l := by exact_mod_cast le_max_left _ _
    gcongr) hl₀
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < 1 / ((l : ℝ) + 1) by positivity)
  refine ⟨(j, l), le_max_right _ _, Metric.mem_ball.2 hj, fun w hw => hb ?_⟩
  have h1 : dist w (q j) < 1 / ((l : ℝ) + 1) := Metric.mem_ball.1 hw
  rw [Metric.mem_ball]
  calc dist w z ≤ dist w (q j) + dist (q j) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans hl) (by rw [dist_comm]; exact lt_trans hj hl)
    _ = ε := add_halves ε

/-- Small balls near a compact set lie in good balls. -/
theorem Good.lebesgue (H : Good G k) (m : ℕ) : ∃ N, ∀ b, Use U m N b → ∃ w : Wit G k, points (bw b) ⊆ w.ball := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (Kc_compact U m) (c := fun w : Wit G k => w.ball)
    (fun w => w.isOpen_ball) fun z hz => mem_iUnion.2 (H z (Kc_sub U m hz))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun b hb => ?_⟩
  have hc : q b.1 ∈ points (bw b) := Metric.mem_ball_self (by positivity)
  obtain ⟨w, hw⟩ := h _ (hb.1 hc)
  refine ⟨w, (Metric.ball_subset_ball ?_).trans hw⟩
  refine le_trans ?_ hN.le
  have : (N : ℝ) ≤ b.2 := by exact_mod_cast hb.2
  gcongr

theorem step_eq {m n : ℕ} {b : ℕ × ℕ} (hb : Use U m n b) (w : Wit G k) (hw : points (bw b) ⊆ w.ball) (x y : ℂ) :
    step G k m n b x y = intDist (toExt w.M) (points (bw b)) x y := by
  unfold step
  split_ifs with h
  · rw [w.read _ hw, internal_eq]
  · by_contra hne
    exact h ⟨hb, mem_of_intDist_ne_top _ (Ne.symm hne)⟩

theorem step_mono {m n n' : ℕ} (h : n ≤ n') (b : ℕ × ℕ) (x y : ℂ) : step G k m n b x y ≤ step G k m n' b x y := by
  unfold step
  by_cases h' : Use U m n' b ∧ x ∈ points (bw b) ∧ y ∈ points (bw b)
  · rw [ite_eq_left h', ite_eq_left ⟨⟨h'.1.1, h.trans h'.1.2⟩, h'.2⟩]
  · rw [ite_eq_right h']; exact le_top

theorem use_mono {m n n' : ℕ} (h : n ≤ n') {b : ℕ × ℕ} (hb : Use U m n' b) : Use U m n b := ⟨hb.1, h.trans hb.2⟩

theorem step_tri {m n N : ℕ} (hN : ∀ b, Use U m N b → ∃ w : Wit G k, points (bw b) ⊆ w.ball) (hn : N ≤ n) :
    Tri (chInf q (step G k m n)) := by
  have hno : ∀ b, ¬ Use U m n b → step G k m n b = fun _ _ => ∞ := fun b hb => by
    funext x y; exact ite_eq_right fun h => hb h.1
  refine chInf_tri (movable_of (TopologicalSpace.denseRange_denseSeq ℂ) (fun b => {y | Use U m n b ∧ y ∈ points (bw b)}) ?_ ?_ ?_ ?_)
  · intro b
    by_cases hb : Use U m n b
    · obtain ⟨w, hw⟩ := hN b (use_mono hn hb)
      intro x y z
      simp only [step_eq hb w hw]
      exact intDist_tri _ _ x y z
    · rw [hno b hb]; intro x y z; simp
  · intro b x y
    by_cases hb : Use U m n b
    · obtain ⟨w, hw⟩ := hN b (use_mono hn hb)
      simp only [step_eq hb w hw]
      exact intDist_comm _ _ x y
    · rw [hno b hb]
  · intro b x y h
    by_cases h' : Use U m n b ∧ x ∈ points (bw b) ∧ y ∈ points (bw b)
    · exact ⟨⟨h'.1, h'.2.1⟩, ⟨h'.1, h'.2.2⟩⟩
    · exact absurd (ite_eq_right h') h
  · rintro b y ⟨hb, hy⟩
    obtain ⟨w, hw⟩ := hN b (use_mono hn hb)
    have h1 := (eventually_internal w.M w.len (bw b).isOpen hy).2
    refine h1.congr fun z => ?_
    rw [step_eq hb w hw, internal_eq]; rfl

/-- **On a good field the family is the glued metric.** -/
theorem Good.fam_eq (H : Good G k) {x y : ℂ} (hx : x ∈ points U) (hy : y ∈ points U) : Fam G U k x y = met G k x y := by
  apply le_antisymm
  · have h3 := intDist_univ H.data.isLength_glueMet ⟨x, hx⟩ ⟨y, hy⟩
    rw [H.glue_eq ⟨x, hx⟩ ⟨y, hy⟩, ← h3]
    refine le_intDist _ fun P hP _ h0 h1 _ => ?_
    have hc : ContinuousOn (fun t => (P t : ℂ)) (Icc 0 1) :=
      (continuous_subtype_val.comp H.data.continuous_val_glueMet).comp_continuousOn hP.2
    have hc' : ContinuousOn P (Icc 0 1) := H.data.continuous_val_glueMet.comp_continuousOn hP.2
    obtain ⟨m, hm⟩ := (ex U).exists_superset_of_isCompact (isCompact_Icc.image_of_continuousOn hc')
    obtain ⟨N, hN⟩ := H.lebesgue (m + 1)
    refine (iInf_le _ (m + 1)).trans (iSup_le fun n => ?_)
    refine (chInf_mono (step_mono (le_max_left n N)) x y).trans ?_
    set n' := max n N
    have hO : IsOpen (Subtype.val '' _root_.interior (ex U (m + 1)) : Set ℂ) := U.isOpen.isOpenMap_subtype_val _ isOpen_interior
    have key := le_of_cover (X := ℂ) (T := fun b : {b // Use U (m + 1) n' b} => points (bw b.1)) (fun b => (bw b.1).isOpen)
      (step_tri hN (le_max_right n N)) (P := fun t => (P t : ℂ)) zero_le_one hc (fun t ht => ?_) (ℓ := H.data.glueMet.len P)
      (fun s t u _ hst htu _ => (H.data.glueMet.len_add _ hst htu).le) (fun b s t hs hst ht hi => ?_)
    · simpa only [h0, h1] using key
    · have h4 : (P t : ℂ) ∈ (Subtype.val '' _root_.interior (ex U (m + 1)) : Set ℂ) :=
        ⟨P t, (ex U).subset_interior_succ m (hm (mem_image_of_mem P ht)), rfl⟩
      obtain ⟨b, hb, hz, hs⟩ := exists_bw hO h4 n'
      exact ⟨⟨b, hs.trans (image_mono interior_subset), hb⟩, hz⟩
    · obtain ⟨w, hw⟩ := hN b.1 (use_mono (le_max_right n N) b.2)
      refine (chInf_le b.1 _ _).trans ?_
      rw [step_eq b.2 w hw, ← H.data.intDist_glueMet w hw]
      exact intDist_le_len _ ⟨hst, hP.2.mono (Icc_subset_Icc hs ht)⟩ hi
  · refine le_iInf fun m => ?_
    obtain ⟨N, hN⟩ := H.lebesgue m
    refine le_iSup_of_le N (le_chInf met_tri (fun b x y => ?_) x y)
    by_cases hb : Use U m N b
    · obtain ⟨w, hw⟩ := hN b hb
      rw [step_eq hb w hw]
      exact (glue_le (fun w : Wit G k => intDist (toExt w.M) w.ball) w x y).trans (intDist_anti _ hw x y)
    · rw [show step G k m N b x y = ∞ from ite_eq_right fun h => hb h.1]; exact le_top

end CriticalFK.P124
