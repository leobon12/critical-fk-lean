import CriticalFK.P227Height
import CriticalFK.P227Tame

/-! P227: the means of all callers of all copies lie in one finite set; the ancestors of a caller are callers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P214

variable {d : DepthReader} {J : AuxiliaryField}

/-- The ancestor of a caller with a shorter address. -/
theorem ancestor {r n : ℕ} {s : Side} {a b : List ℕ} {W : Wall} (hW : comparisonWalls J n = some W) (hp : WallParity false W)
    (hr : n = r ∨ Disjoint (wallTrace (comparisonWalls J) r) (W.side s)) (h : (callerFrom d J r n s (a ++ b)).node.present = true) :
    CanonicalCaller d J r (callerFrom d J r n s a) ∧
      (callerFrom d J r n s (a ++ b)).node = b.foldl (nextHalf (callerFrom d J r n s a).root.mean) (callerFrom d J r n s a).node := by
  have e : (callerFrom d J r n s (a ++ b)).node = b.foldl (nextHalf (callerFrom d J r n s a).root.mean) (callerFrom d J r n s a).node :=
    sweepNode_append _ _ _ a b
  refine ⟨⟨n, s, a, W, hW, hp, hr, rfl, ?_⟩, e⟩
  rw [e] at h
  exact foldl_present _ b _ h

/-- The labels of a layer with mean k. -/
def Stp (k : ℤ) : NP := fun E m h => m = k → ∀ n, CellIndex E (halfLayer E m h) n →
  (halfLayer E m h).label n / heightGap = m - 1 ∨ (halfLayer E m h).label n / heightGap = m + 1

theorem meas_stp (hs : FamMeas) (k : ℤ) : (Stp k).Meas := fun U => by
  have hZ : MeasurableSet {q : Window × Layer | ∀ n, CellIndex q.1 q.2 n → q.2.label n / heightGap = k - 1 ∨ q.2.label n / heightGap = k + 1} := by
    simp only [ofPred_forall]
    refine .iInter fun n => P212.meas_imp (P202.measurableSet_cellIndex n) ?_
    have hl : Measurable fun q : Window × Layer => q.2.label n / heightGap := ((P202.measurable_label_apply n).comp measurable_snd).div_const heightGap
    exact (hl (measurableSet_singleton ((k : ℝ) - 1))).union (hl (measurableSet_singleton ((k : ℝ) + 1)))
  have h1 := meas_layerNP hs hZ U
  have h2 : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  have h3 : MeasurableSet {y : Window × ℝ × Fld U | y.2.1 = k} := (measurable_fst.comp measurable_snd) (measurableSet_singleton (k : ℝ))
  convert (h2.inter h3.compl).union (h1.inter h3) using 1
  ext y
  simp only [Stp, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
  by_cases hy : y.2.1 = k
  · simp only [hy, not_true_eq_false, and_false, false_or, and_true, true_implies]
  · simp only [hy, not_false_eq_true, and_true, false_implies, and_false, or_false]

theorem null_stp (h1 : U6_1a) (k : ℤ) : (Stp k).Null := fun E hE m => by
  have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
    h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith [heightGap_pos])
  have hq : Measurable fun T : Fld E => (T, halfLayer E m T) := measurable_id.prodMk hF.1
  filter_upwards [ae_of_ae_map hq.aemeasurable hF.2.2.2.1] with S ha _ n hn
  have h0 := heightGap_pos.ne'
  rcases ha.2.2.2 n hn with h | h <;> rw [h]
  · left; field_simp
  · right; field_simp

/-- The means along a sweep. -/
theorem fold_means {c : ℝ} {D : Window} {h : Fld D} {k : ℤ} (hc : c = k)
    (H : ∀ a, (sweepNode D c h a).present = true → ∀ j, atNode (Stp j) (sweepNode D c h a)) :
    ∀ a, (sweepNode D c h a).present = true → ∃ j : ℤ, |j| ≤ 2 ∧ (sweepNode D c h a).mean = c + j := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun _ => ⟨0, by simp, by simp [sweepNode, rootNode]⟩
  | append_singleton a i ih =>
    intro hp
    have e : sweepNode D c h (a ++ [i]) = nextHalf c (sweepNode D c h a) i := sweepNode_append _ _ _ a [i]
    rw [e] at hp ⊢
    have h1 : (sweepNode D c h a).present = true ∧ (sweepNode D c h a).active = true ∧ CellIndex _ _ i := of_decide_eq_true hp
    obtain ⟨j, hj, hm⟩ := ih h1.1
    have h2 : j ≠ 2 ∧ j ≠ -2 := by
      cases ha : a using List.reverseRecOn with
      | nil =>
        subst ha
        have h0 : (sweepNode D c h []).mean = c := rfl
        rw [h0] at hm
        have : (j : ℝ) = 0 := by linarith
        have : j = 0 := by exact_mod_cast this
        subst this; constructor <;> norm_num
      | append_singleton a' i' =>
        subst ha
        rw [sweepNode_append _ _ _ a' [i']] at h1 hm
        have h3 := (of_decide_eq_true h1.2.1).2
        have hm' : (halfLayer (sweepNode D c h a').domain (sweepNode D c h a').mean (sweepNode D c h a').field).label i' / heightGap = c + j := hm
        rw [hm'] at h3
        constructor
        · rintro rfl; exact h3.2 (by push_cast; ring)
        · rintro rfl; exact h3.1 (by push_cast; ring)
    have hk : (sweepNode D c h a).mean = ((k + j : ℤ) : ℝ) := by rw [hm, hc]; push_cast; ring
    have hb := abs_le.1 hj
    rcases H a h1.1 (k + j) hk i h1.2.2 with h | h
    · exact ⟨j - 1, abs_le.2 ⟨by omega, by omega⟩, by
        show _ / heightGap = _
        rw [h, hm]; push_cast; ring⟩
    · exact ⟨j + 1, abs_le.2 ⟨by omega, by omega⟩, by
        show _ / heightGap = _
        rw [h, hm]; push_cast; ring⟩

/-- **Finitely many means.** -/
theorem means_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) : ∃ F : Set ℝ, F.Finite ∧
    ∀ᵐ b ∂P, ∀ s r C, CanonicalCaller d (b.scalar s) r C → C.node.mean ∈ F ∧ C.root.mean ∈ F := by
  have hJ : ∀ᵐ b ∂P, ∀ s, P223.GoodJ (b.scalar s) := P231.ae_scalar hP (P223.ae_goodJ h1 hb hh)
  have hS := ae_all_iff.2 fun k : ℤ => comparison_ae h1 hb hh (meas_stp (famMeas_of h1) k) (null_stp h1 k) hP
  refine ⟨(fun j : ℤ => (j : ℝ)) '' Icc (-10) 10, (finite_Icc _ _).image _, ?_⟩
  filter_upwards [hJ, hS] with b hJ hS s r C hC
  obtain ⟨n, σ, a, W, hW, hp, hr, rfl, hC⟩ := hC
  obtain ⟨w₁, -⟩ := P223.comparison_parity (hJ s).valid hW hp
  have hl := ((hJ s).valid false).1 W ⟨_, w₁⟩
  have hroot : ∃ k : ℤ, |k| ≤ 5 ∧ (callerFrom d (b.scalar s) r n σ a).root.mean = k := by
    have e : (callerFrom d (b.scalar s) r n σ a).root.mean = W.datum σ / heightGap := by
      show (selectedWall _ n).datum σ / heightGap = _
      simp [selectedWall, hW]
    have h0 := heightGap_pos.ne'
    have h3 := hl.2.2
    rw [e]
    obtain ⟨e', he, he'⟩ : ∃ e' : ℤ, |e'| ≤ 1 ∧ σ.sign = e' := by
      cases σ
      · exact ⟨-1, by norm_num, by simp [Side.sign]⟩
      · exact ⟨1, by norm_num, by simp [Side.sign]⟩
    have he2 := abs_le.1 he
    refine ⟨W.level + e', abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [Wall.datum, sideHeight, integerHeight, he']
    push_cast; field_simp
  obtain ⟨k, hk, hke⟩ := hroot
  have hk' := abs_le.1 hk
  refine ⟨?_, k, ⟨by omega, by omega⟩, hke.symm⟩
  obtain ⟨j, hj, hje⟩ := fold_means (h := (callerFrom d (b.scalar s) r n σ a).root.field) hke (fun a' ha' j =>
    hS j s r _ ⟨n, σ, a', W, hW, hp, hr, rfl, ha'⟩) a hC
  have hj' := abs_le.1 hj
  refine ⟨k + j, ⟨by omega, by omega⟩, ?_⟩
  show _ = (callerFrom d (b.scalar s) r n σ a).node.mean
  rw [show (callerFrom d (b.scalar s) r n σ a).node.mean = _ from hje, hke]; push_cast; rfl

end CriticalFK.P227
#print axioms CriticalFK.P227.means_ae
#print axioms CriticalFK.P227.ancestor
