import CriticalFK.P1090Cells
import CriticalFK.P1090Mesh
import CriticalFK.P203GenerationVariance

/-! P1090: the Green variance of a plane test off the n-th generation tends to zero, for both sides of
a wall. Only the cells which meet the support matter, and these are small in the plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1090
open S10 P801 P201

/-- The Green variance only sees the pieces which carry the test. -/
theorem green_local {V C : Set ℂ} (hV : IsOpen V) (hC : IsOpen C) (hCV : C ⊆ V) (hVC : IsOpen (V \ C))
    {φ : ℂ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) (h0 : ∀ z ∈ V \ C, φ z = 0) :
    greenCov V φ φ = greenCov C φ φ := by
  have h1 : V.indicator φ = C.indicator φ := by
    funext z
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz, indicator_of_mem (hCV hz)]
    · rw [indicator_of_notMem hz]
      by_cases hz' : z ∈ V
      · rw [indicator_of_mem hz', h0 z ⟨hz', hz⟩]
      · rw [indicator_of_notMem hz']
  have e1 := InteractingSLE.GFF.zeroGFFTestCov_indicator (⟨V, hV⟩ : Window) hc hs hc hs
  have e2 := InteractingSLE.GFF.zeroGFFTestCov_indicator (⟨C, hC⟩ : Window) hc hs hc hs
  have e3 := Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general (V := V) hC hCV hVC (φ := C.indicator φ)
    fun z hz => indicator_of_notMem hz _
  show QuantumZipper.zeroGFFTestCov V φ φ = QuantumZipper.zeroGFFTestCov C φ φ
  refine e1.symm.trans (Eq.trans ?_ e2)
  show QuantumZipper.zeroGFFTestCov V (V.indicator φ) (V.indicator φ) = _
  rw [h1]; exact e3

/-- Points close on the sphere to a compact set of the plane are close in the plane. -/
theorem close_of_sphere {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ z ∈ K, ∀ w : ℂ, dist ((z : Sp)) (w : Sp) ≤ ε → dist z w < η := by
  by_contra hcon
  push Not at hcon
  choose z hz w hw hzw using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hz
  have h1 : Tendsto (fun n => ((z (φ n) : ℂ) : Sp)) atTop (𝓝 (a : Sp)) :=
    (OnePoint.continuous_coe.tendsto a).comp ha
  have h2 : Tendsto (fun n => dist ((z (φ n) : ℂ) : Sp) (w (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => hw (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h3 : Tendsto (fun n => ((w (φ n) : ℂ) : Sp)) atTop (𝓝 (a : Sp)) :=
    (tendsto_iff_of_dist h2).1 h1
  have h4 : Tendsto (fun n => w (φ n)) atTop (𝓝 a) :=
    (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 h3
  have h5 : Tendsto (fun n => dist (z (φ n)) (w (φ n))) atTop (𝓝 (dist a a)) := Tendsto.dist ha h4
  rw [dist_self] at h5
  obtain ⟨n, hn⟩ := (h5.eventually_lt_const hη).exists
  exact absurd hn (not_lt.2 (hzw _))

/-- The generation cells of a layer, read on the sphere. -/
def OnTree (D : JordanHierarchy) (U : Window) (A : ℕ → Layer) : Prop :=
  ∀ n i, idx (off U (A n)) i → ∃ s : List ℕ, s.length = n + 1 ∧ D.tree.active s ∧
    points (cel (off U (A n)) i) = pt ⁻¹' D.tree.domain s ∧ (A n).label i = D.height s

/-- **The variance off the generations tends to zero.** -/
theorem variance_tendsto {D : JordanHierarchy} {U : Window} {A : ℕ → Layer} (hD : OnTree D U A)
    (φ : PlaneTest) : Tendsto (fun n => greenCov (points U \ (A n).trace) φ φ) atTop (𝓝 0) := by
  have hc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  set K : Set ℂ := tsupport (φ : ℂ → ℝ)
  have hK : IsCompact K := hs.isCompact
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  let B : Window := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
  have hB : Bornology.IsBounded (points B) := Metric.isBounded_ball
  let ψ : Test B := ⟨φ, φ.contDiff, hs, hR.trans (Metric.ball_subset_ball (by linarith))⟩
  set I : ℝ := ∫ z in points B, ψ z ^ 2
  have key : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop, 0 ≤ greenCov (points U \ (A n).trace) φ φ ∧
      greenCov (points U \ (A n).trace) φ φ ≤ ((2 * (2 * η)) ^ 2 * (2 * Real.pi)) * I := by
    intro η hη hη1
    obtain ⟨ε, hε, hclose⟩ := close_of_sphere hK hη
    have hm := (tendsto_add_atTop_nat 1).eventually (mesh D hε)
    filter_upwards [hm] with n hn
    set O : Window := off U (A n)
    let W : ℕ → Window := fun i => if ((cel O i : Set ℂ) ∩ K).Nonempty then cel O i else ⊥
    have hWO : ∀ i, W i ≤ cel O i := fun i => by simp only [W]; split_ifs; exacts [le_rfl, bot_le]
    have hWb : ∀ i, ¬((cel O i : Set ℂ) ∩ K).Nonempty → points (W i) = ∅ := fun i h => by
      simp only [W, ite_eq_right h]; rfl
    have hnear : ∀ i, ((cel O i : Set ℂ) ∩ K).Nonempty → ∃ z ∈ K, ∀ w ∈ points (W i), dist z w < η := by
      rintro i ⟨z, hz, hzK⟩
      refine ⟨z, hzK, fun w hw => ?_⟩
      have hi : idx O i := (mem_cel.1 hz).2.2
      obtain ⟨s, hl, ha, he, -⟩ := hD n i hi
      have hz' : z ∈ pt ⁻¹' D.tree.domain s := he ▸ hz
      have hw' : w ∈ pt ⁻¹' D.tree.domain s := he ▸ hWO i hw
      exact hclose z hzK w ((Metric.dist_le_diam_of_mem (bdd _) hz' hw').trans (hn s hl ha))
    have hWB : ∀ i, W i ≤ B := fun i w hw => by
      by_cases h : ((cel O i : Set ℂ) ∩ K).Nonempty
      · obtain ⟨z, hz, h1⟩ := hnear i h
        have h2 := hR hz
        rw [Metric.mem_ball] at h2
        show w ∈ Metric.ball (0 : ℂ) (R + 1)
        rw [Metric.mem_ball]
        have h3 := h1 w hw
        rw [dist_comm] at h3
        linarith [dist_triangle w z 0]
      · have h1 : w ∈ points (W i) := hw
        rw [hWb i h] at h1
        exact absurd h1 (notMem_empty w)
    have hdiam : ∀ i, Metric.diam (points (W i)) ≤ 2 * η := fun i => by
      by_cases h : ((cel O i : Set ℂ) ∩ K).Nonempty
      · obtain ⟨z, hz, h1⟩ := hnear i h
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
        have h2 := h1 x hx
        rw [dist_comm] at h2
        linarith [dist_triangle x z y, h1 y hy]
      · rw [hWb i h, Metric.diam_empty]; positivity
    have hdisj : Pairwise fun i j => Disjoint (points (W i)) (points (W j)) := fun i j hij =>
      (P203.disjoint_cells O hij).mono (hWO i) (hWO j)
    set C : Set ℂ := ⋃ i, points (W i)
    have hCo : IsOpen C := isOpen_iUnion fun i => (W i).isOpen
    have hCO : C ⊆ (O : Set ℂ) := iUnion_subset fun i => (hWO i).trans (cel_le _ _)
    have hOC : (O : Set ℂ) \ C = ⋃ i ∈ {i | ¬((cel O i : Set ℂ) ∩ K).Nonempty}, (cel O i : Set ℂ) := by
      ext z
      simp only [mem_diff, mem_iUnion, mem_ofPred_eq, exists_prop, C, not_exists]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨ix O z, fun h => h2 (ix O z) ?_, mem_cel_ix h1⟩
        simp only [W, ite_eq_left h]; exact mem_cel_ix h1
      · rintro ⟨i, h1, h2⟩
        refine ⟨cel_le _ _ h2, fun j hj => ?_⟩
        have e : j = i := (mem_cel.1 (hWO j hj)).2.1.symm.trans (mem_cel.1 h2).2.1
        subst e
        rw [hWb j h1] at hj; exact hj
    have hloc : greenCov (O : Set ℂ) φ φ = greenCov C φ φ := by
      refine green_local O.isOpen hCo hCO ?_ hc hs fun z hz => ?_
      · rw [hOC]; exact isOpen_biUnion fun i _ => (cel O i).isOpen
      · rw [hOC] at hz
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hz
        obtain ⟨i, h1, h2⟩ := hz
        exact image_eq_zero_of_notMem_tsupport fun h => h1 ⟨z, h2, h⟩
    have hle := P203.green_union_le_of_diameter hB hWB hdisj (by positivity : 0 < 2 * η) hdiam ψ
    have h0 := P201.gv_nonneg hB (W := ⟨C, hCo⟩) (iUnion_subset hWB) ψ
    show 0 ≤ greenCov (O : Set ℂ) φ φ ∧ greenCov (O : Set ℂ) φ φ ≤ _
    rw [hloc]
    exact ⟨h0, hle⟩
  have hI : Tendsto (fun η : ℝ => ((2 * (2 * η)) ^ 2 * (2 * Real.pi)) * I) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => ((2 * (2 * η)) ^ 2 * (2 * Real.pi)) * I) (𝓝 0)
        (𝓝 (((2 * (2 * 0)) ^ 2 * (2 * Real.pi)) * I)) := Continuous.tendsto (by fun_prop) 0
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [key 1 one_pos le_rfl] with n hn using ha.trans_le hn.1
  · obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (((hI.eventually_lt_const hb).and
      (Iic_mem_nhds one_pos |> mem_nhdsWithin_of_mem_nhds)).and self_mem_nhdsWithin).exists
    filter_upwards [key η h3 h2] with n hn using hn.2.trans_lt h1

/-- Heights grow by one gap in each step. -/
theorem height_le (D : JordanHierarchy) : ∀ s : List ℕ, D.tree.active s →
    |D.height s| ≤ |D.height []| + s.length * (2 * heightGap) := by
  intro s
  have hg := gap_pos
  induction s with
  | nil => intro _; simp
  | cons i s ih =>
    intro h
    have h1 := ih (D.tree.parent_active _ _ h)
    have h2 : |D.height (i :: s)| ≤ |D.height s| + 2 * heightGap := by
      rcases D.steps i s h with e | e <;> rw [e]
      · exact (abs_sub _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * heightGap)])
      · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * heightGap)])
    rw [List.length_cons]
    push_cast
    linarith

theorem mean_le {D : JordanHierarchy} {U : Window} {A : ℕ → Layer} (hD : OnTree D U A) {c : ℝ}
    (hc : D.height [] = c) (n : ℕ) (z : ℂ) : |layerMean U (A n) z| ≤ P203.generationBound c n := by
  rw [layerMean_eq]
  split_ifs with h
  · obtain ⟨s, hl, ha, -, he⟩ := hD n _ (ix_spec h).1
    rw [he]
    refine (height_le D s ha).trans ?_
    rw [hc, hl]; exact le_rfl
  · rw [abs_zero]; exact P203.generationBound_nonneg c n

/-- The filled layers of a fine field which is realized on the sphere are on the tree. -/
theorem onTree {D : JordanHierarchy} {U : Window} {c : ℝ} {h : Fld U} (hf : TreeFine U c h)
    (hr : RealizesHierarchy (diskHierarchy U c h) D) :
    OnTree D U (fun n => P203.generationLayer U c n h) := by
  intro n i hi
  obtain ⟨s, hl, ha, he⟩ := (generation_cells hf n).1.2 i hi
  have ha' : D.tree.active s := (hr.1 s).2 (by
    show decide (S43.ActiveNode U c h s) = true
    rw [decide_eq_true_eq, P38.s43_activeNode]; exact ha)
  have e : (diskHierarchy U c h).state s = P38.nodeState U c h s := P38.s43_nodeState U c h s
  refine ⟨s, hl, ha', ?_, ?_⟩
  · rw [← hr.2.1 s ha', e, he]
  · rw [hr.2.2 s ha', e, he]

#print axioms variance_tendsto
#print axioms mean_le
#print axioms onTree
end CriticalFK.P1090
