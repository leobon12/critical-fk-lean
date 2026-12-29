import CriticalFK.P357Level
import CriticalFK.P202SideSmall

/-! The nested layers are measurable functions of the window, the constant and the field of the plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint CriticalFK.S10
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P201

theorem if_univ_label (U : Window) (x : P201.Rec) (k : ℕ) : (fillL U univ x).label k =
    (x.2 (ix (off U x.1) (rationalPoint k))).label
      (ix (off (cel (off U x.1) (ix (off U x.1) (rationalPoint k)))
        (x.2 (ix (off U x.1) (rationalPoint k)))) (rationalPoint k)) := by
  unfold fillL
  simp

section fill
variable {X : Type} [MeasurableSpace X] {U : X → Window} {a : X → Layer} {g : X → ℕ → Layer}

theorem meas_fill (hU : Measurable U) (ha : Measurable a) (hg : ∀ i, Measurable fun x => g x i) :
    Measurable fun x => fillL (U x) univ (a x, g x) := by
  have h0 : Measurable fun x => off (U x) (a x) :=
    Measurable.comp (g := fun q : Window × Layer => off q.1 q.2) meas_off (hU.prodMk ha)
  refine meas_layer (fun n => ?_) fun k => ?_
  · have e : {x | ((fillL (U x) univ (a x, g x)).trace ∩ bl n).Nonempty} =
        {x | ((a x).trace ∩ bl n).Nonempty} ∪ ⋃ i, ({x | idx (off (U x) (a x)) i} ∩
          {x | ((g x i).trace ∩ bl n).Nonempty}) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨z, hz, hz'⟩
        obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hz _ (bl n).isOpen hz'
        rcases h2 with h2 | h2
        · exact Or.inl ⟨w, h2, h1⟩
        · simp only [mem_iUnion, exists_prop] at h2
          obtain ⟨i, ⟨h3, -⟩, h5⟩ := h2
          exact Or.inr ⟨i, h3, w, h5, h1⟩
      · rintro (⟨w, h1, h2⟩ | ⟨i, h3, w, h5, h1⟩)
        · exact ⟨w, fill_sub h1, h2⟩
        · refine ⟨w, subset_closure (Or.inr ?_), h1⟩
          simp only [mem_iUnion, exists_prop]
          exact ⟨i, ⟨h3, mem_univ _⟩, h5⟩
    rw [e]
    exact (ha (meas_hit (bl n).isOpen)).union (MeasurableSet.iUnion fun i =>
      (h0 (meas_idx i)).inter ((hg i) (meas_hit (bl n).isOpen)))
  · have hi : Measurable fun x => ix (off (U x) (a x)) (rationalPoint k) := meas_ix2 h0 measurable_const
    have e : (fun x => (fillL (U x) univ (a x, g x)).label k) = fun x =>
        (fun i (x : X) => (g x i).label (ix (off (cel (off (U x) (a x)) i) (g x i)) (rationalPoint k)))
          (ix (off (U x) (a x)) (rationalPoint k)) x := by
      funext x
      exact if_univ_label _ _ _
    rw [e]
    refine meas_diag hi (f := fun i (x : X) => (g x i).label
      (ix (off (cel (off (U x) (a x)) i) (g x i)) (rationalPoint k))) fun i => ?_
    have h2 : Measurable fun x => off (cel (off (U x) (a x)) i) (g x i) :=
      Measurable.comp (g := fun q : Window × Layer => off q.1 q.2) meas_off (((meas_cel i).comp h0).prodMk (hg i))
    exact meas_diag (meas_ix2 h2 measurable_const) (f := fun j (x : X) => (g x i).label j)
      fun j => (meas_lab j).comp (hg i)
end fill

/-- The nested layers of the restriction of a field of the plane. -/
def lp (n : ℕ) (q : Window × ℝ × PlaneField) : Layer := lv q.1 q.2.1 n (restrictField q.1 q.2.2)

theorem meas_lp (h1 : TV) (n : ℕ) : Measurable (lp n) := by
  have hF := P202.measurable_firstLayer h1.1 ⊤
  induction n with
  | zero =>
      have e : lp 0 = P202.firstLayer ⊤ := funext fun q => (P202.firstLayer_of_le (U := ⊤) (p := q) le_top).symm
      rw [e]; exact hF
  | succ n ih =>
      have h0 : Measurable fun q : Window × ℝ × PlaneField => off q.1 (lp n q) :=
        Measurable.comp (g := fun q : Window × Layer => off q.1 q.2) meas_off (measurable_fst.prodMk ih)
      let g : Window × ℝ × PlaneField → ℕ → Layer := fun q i =>
        if idx (off q.1 (lp n q)) i then P202.firstLayer ⊤ (cel (off q.1 (lp n q)) i, (lp n q).label i, q.2.2)
        else emptyLayer
      have hg : ∀ i, Measurable fun q => g q i := fun i => Measurable.ite (h0 (meas_idx i))
        (hF.comp (((meas_cel i).comp h0).prodMk (((meas_lab i).comp ih).prodMk (measurable_snd.comp measurable_snd))))
        measurable_const
      have e : lp (n + 1) = fun q => fillL q.1 univ (lp n q, g q) := by
        funext q
        show fillL q.1 univ (lp n q, fun i => FF q.1 univ (HH g2 g2) i (lp n q) (restrictField q.1 q.2.2)) = _
        congr 2
        funext i
        unfold FF SelAt
        by_cases h : idx (off q.1 (lp n q)) i
        · rw [ite_eq_left ⟨h, mem_univ _⟩]
          show _ = ite _ _ _
          rw [ite_eq_left h, P202.firstLayer_of_le (U := ⊤) (p := (_, _, _)) le_top]
          show twoValued _ _ _ _ _ = twoValued _ _ _ _ _
          congr 1
          exact P202.restrict_restrict le_top ((cel_le _ _).trans (off_le _ _)) q.2.2
        · rw [ite_eq_right fun h' => h h'.1]
          show _ = ite _ _ _
          rw [ite_eq_right h]
      rw [e]
      exact meas_fill measurable_fst ih hg

/-- The integral of the mean of the nested layer. -/
def mp (n : ℕ) (φ : PlaneTest) (q : Window × ℝ × PlaneField) : ℝ := ∫ z, layerMean q.1 (lp n q) z * φ z

theorem meas_mp (h1 : TV) (n : ℕ) (φ : PlaneTest) : Measurable (mp n φ) := by
  have h : Measurable fun q : (Window × ℝ × PlaneField) × ℂ => layerMean q.1.1 (lp n q.1) q.2 :=
    meas_lm (measurable_fst.comp measurable_fst) ((meas_lp h1 n).comp measurable_fst) measurable_snd
  have h2 : StronglyMeasurable fun q : (Window × ℝ × PlaneField) × ℂ => layerMean q.1.1 (lp n q.1) q.2 * φ q.2 :=
    (h.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact h2.integral_prod_right'.measurable

/-- The variance left after the nested layer. -/
def vp (n : ℕ) (φ : PlaneTest) (q : Window × ℝ × PlaneField) : ℝ := greenCov (points (off q.1 (lp n q))) φ φ

theorem meas_vp (h1 : TV) (n : ℕ) (φ : PlaneTest) : Measurable (vp n φ) := by
  have h0 : Measurable fun q : Window × ℝ × PlaneField => off q.1 (lp n q) :=
    Measurable.comp (g := fun q : Window × Layer => off q.1 q.2) meas_off (measurable_fst.prodMk (meas_lp h1 n))
  have h2 : Measurable fun D : Window => greenCov (points D) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact h2.comp h0

end CriticalFK.P357
