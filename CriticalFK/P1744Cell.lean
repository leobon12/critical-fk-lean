import CriticalFK.P1744Fix

/-! P1744: what one cell reads in a small window: the stopping rule, the aligned codes along the place, the product of the bounds.
All of it is a measurable function of the pair in the window. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348

variable {Rl : ℝ} (F : FT Rl)

theorem M32 : (32 : ℝ) ≤ F.M := by have h := F.e.hm; rw [F.hm] at h; exact h
theorem Ro30 : F.e.Ro = 30 := F.hRo

/-- The index of the code of generation j around x. -/
def idx (x : ℂ) (j : ℕ) : ℤ × ℤ := (ci gT.gridMesh F.M x.re j, ci gT.gridMesh F.M x.im j)

theorem idx_near (x : ℂ) (j : ℕ) : ‖lat gT.gridMesh F.M j (idx F x j) - x‖ ≤ gT.gridMesh * rr F.M j :=
  cpt_near F.mesh.1 F.hM2 x j

/-- The circle reading in the window. -/
def AW {W : Window} (p : LocalPair W) (j : ℕ) (n : ℤ × ℤ) : ℝ :=
  -(quantumCircle p.1 (lat gT.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j))

/-- The label of the level l. -/
def lb (N r l : ℕ) : ℤ := ((N + r + F.q * l : ℕ) : ℤ)

/-- The codes around z of the generations below k with radius at most ρ and good labels of the class r. -/
def CD (N r : ℕ) (G : Finset ℤ) (ρ : ℝ) (k : ℕ) (z : ℂ) : Finset GridCode :=
  (((Finset.range k).filter fun j => rr F.M j ≤ ρ) ×ˢ ((Finset.range (F.P N r).n).filter fun l => lb F N r l ∈ G)).image
    fun a => cd F.k0 a.1 (idx F z a.1) (lb F N r a.2)

theorem mem_CD {N r : ℕ} {G : Finset ℤ} {ρ : ℝ} {k : ℕ} {z : ℂ} {c : GridCode} : c ∈ CD F N r G ρ k z ↔
    ∃ j < k, rr F.M j ≤ ρ ∧ ∃ l < (F.P N r).n, lb F N r l ∈ G ∧ c = cd F.k0 j (idx F z j) (lb F N r l) := by
  unfold CD
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, l, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩; exact ⟨j, h1, h2, l, h3, h4, rfl⟩
  · rintro ⟨j, h1, h2, l, h3, h4, rfl⟩; exact ⟨j, l, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

theorem shell_cd (j : ℕ) (n : ℤ × ℤ) (i : ℤ) : gridShell gT (cd F.k0 j n i) = ⟨lat gT.gridMesh F.M j n, rr F.M j, i, F.k0 * j⟩ := cd_shell _ _ _ _ _

/-- The alignment of a code in the window. -/
abbrev Al {W : Window} (p : LocalPair W) (c : GridCode) : Prop := Aligned gT (fun z r => quantumCircle p.1 z r) (F.w / 4) (gridShell gT c)

/-- The aligned codes with pair in T. -/
def DD {W : Window} (T : Set (LocalPair Uw)) (N r : ℕ) (G : Finset ℤ) (ρ : ℝ) (k : ℕ) (z : ℂ) (p : LocalPair W) : Finset GridCode :=
  (CD F N r G ρ k z).filter fun c => Al F p c ∧ locW Uw gT p c ∈ T

/-- The cell is stopped at generation k, among the generations with radius at most ρ. -/
def SR {W : Window} (ρ b : ℝ) (k : ℕ) (z : ℂ) (p : LocalPair W) : Prop :=
  rr F.M k ≤ ρ ∧ 5 / 4 * b ≤ AW F p k (idx F z k) ∧ ∀ j < k, rr F.M j ≤ ρ → AW F p j (idx F z j) < 5 / 4 * b

/-- The product of the bounds of a stopped cell. -/
def psi {W : Window} (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (T : Set (LocalPair Uw)) (N r : ℕ) (G : Finset ℤ) (ρ b : ℝ) (k : ℕ) (z : ℂ)
    (p : LocalPair W) : ℝ≥0∞ :=
  if SR F ρ b k z p then ∏ c ∈ DD F T N r G ρ k z p, Φ (gridShell gT c).label (locW Uw gT p c) else 0

/-- The places of the cell lie in the window. -/
def Lc (W : Window) (ρ : ℝ) (k : ℕ) (z : ℂ) : Prop :=
  ∀ j ≤ k, rr F.M j ≤ ρ → Metric.closedBall (lat gT.gridMesh F.M j (idx F z j)) (2 * (rr F.M j * F.e.Ro)) ⊆ points W

theorem in_of {W : Window} {j : ℕ} {n : ℤ × ℤ} (h : Metric.closedBall (lat gT.gridMesh F.M j n) (2 * (rr F.M j * F.e.Ro)) ⊆ points W)
    (i : ℤ) : In Uw W gT (cd F.k0 j n i) := by
  have hr := rr_pos F.hM2 j
  rw [Ro30] at h
  have e := shell_cd F j n i
  refine ⟨⟨(diff_aff _ _).differentiableOn, (inj_aff (by rw [e]; exact hr)).injOn, fun y hy => h ?_⟩, ?_, ?_⟩
  · rw [e, Metric.mem_closedBall, dist_aff_center hr]
    have : ‖y‖ < 5 := hy.2
    nlinarith
  · rw [e]; change 0 < (30 : ℝ) * rr F.M j; positivity
  · rw [e]; change Metric.closedBall _ (2 * ((30 : ℝ) * rr F.M j)) ⊆ _; rw [mul_comm (30 : ℝ)]; exact h

theorem in_CD {W : Window} {N r : ℕ} {G : Finset ℤ} {ρ : ℝ} {k : ℕ} {z : ℂ} (h : Lc F W ρ k z) {c : GridCode} (hc : c ∈ CD F N r G ρ k z) :
    In Uw W gT c := by
  obtain ⟨j, h1, h2, l, -, -, rfl⟩ := (mem_CD F).1 hc
  exact in_of F (h j h1.le h2) _

/-! ### Measurability -/

theorem meas_AW {W : Window} (j : ℕ) (n : ℤ × ℤ) : Measurable fun p : LocalPair W => AW F p j n :=
  (((P40.measurable_circle _ _ _).comp measurable_fst).add_const _).neg

theorem meas_SR {W : Window} (ρ b : ℝ) (k : ℕ) (z : ℂ) : MeasurableSet {p : LocalPair W | SR F ρ b k z p} := by
  have e : {p : LocalPair W | SR F ρ b k z p} = {_p | rr F.M k ≤ ρ} ∩ ({p | 5 / 4 * b ≤ AW F p k (idx F z k)} ∩
      ⋂ j ∈ Finset.range k, {p | rr F.M j ≤ ρ → AW F p j (idx F z j) < 5 / 4 * b}) := by ext p; simp [SR]
  rw [e]
  refine (MeasurableSet.const _).inter ((measurableSet_le measurable_const (meas_AW F _ _)).inter (Finset.measurableSet_biInter _ fun j _ => ?_))
  simp only [imp_iff_not_or, ofPred_or]
  exact (MeasurableSet.const _).union (measurableSet_lt (meas_AW F _ _) measurable_const)

theorem meas_Al {W : Window} (c : GridCode) : MeasurableSet {p : LocalPair W | Al F p c} := by
  have m1 : Measurable fun p : LocalPair W => quantumCircle p.1 (gridShell gT c).center (gT.outerCircle * (gridShell gT c).radius) :=
    (P40.measurable_circle _ _ _).comp measurable_fst
  unfold Al Aligned
  exact (MeasurableSet.const _).inter (measurableSet_le ((m1.add_const _).add_const _).abs measurable_const)

theorem meas_in {W : Window} {T : Set (LocalPair Uw)} (hT : MeasurableSet T) {c : GridCode} (h : In Uw W gT c) :
    MeasurableSet {p : LocalPair W | Al F p c ∧ locW Uw gT p c ∈ T} := (meas_Al F c).inter (measurable_locW Uw_ne h hT)

theorem meas_psi {W : Window} {Φ : ℤ → LocalPair Uw → ℝ≥0∞} {T : Set (LocalPair Uw)} (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T)
    {N r : ℕ} {G : Finset ℤ} {ρ b : ℝ} {k : ℕ} {z : ℂ} (h : Lc F W ρ k z) : Measurable (psi F (W := W) Φ T N r G ρ b k z) := by
  unfold psi DD
  simp only [Finset.prod_filter]
  refine Measurable.ite (meas_SR F ρ b k z) (Finset.measurable_prod _ fun c hc => ?_) measurable_const
  exact Measurable.ite (meas_in F hT (in_CD F h hc)) ((hΦ _).comp (measurable_locW Uw_ne (in_CD F h hc))) measurable_const

theorem meas_DD {W : Window} {T : Set (LocalPair Uw)} (hT : MeasurableSet T) {N r : ℕ} {G : Finset ℤ} {ρ : ℝ} {k : ℕ} {z : ℂ}
    (h : Lc F W ρ k z) (C : Finset GridCode) : MeasurableSet {p : LocalPair W | DD F T N r G ρ k z p = C} := by
  have m : Measurable fun p : LocalPair W => DD F T N r G ρ k z p := by
    refine measurable_finset_iff.2 fun c => measurableSet_setOfPred.1 ?_
    by_cases hc : c ∈ CD F N r G ρ k z
    · have e : {p : LocalPair W | c ∈ DD F T N r G ρ k z p} = {p | Al F p c ∧ locW Uw gT p c ∈ T} := by ext p; simp [DD, hc]
      rw [e]; exact meas_in F hT (in_CD F h hc)
    · have e : {p : LocalPair W | c ∈ DD F T N r G ρ k z p} = ∅ := by ext p; simp [DD, hc]
      rw [e]; exact MeasurableSet.empty
  exact measurable_fin m {C}

/-! ### The annuli of the aligned codes are disjoint -/

theorem rr_small {j j' : ℕ} (h : j < j') : 32 * rr F.M j' ≤ rr F.M j := by
  have h1 : rr F.M j' ≤ rr F.M (j + 1) := rr_anti F.hM2 h
  have h2 := rr_pos F.hM2 j; have hM := M32 F
  rw [rr_succ, mul_one_div] at h1
  have h3 : rr F.M j / F.M ≤ rr F.M j / 32 := div_le_div_of_nonneg_left h2.le (by norm_num) hM
  linarith

theorem apart (z : ℂ) {j j' : ℕ} (h : j < j') {y : ℂ} (h1 : rr F.M j / 2 < dist y (lat gT.gridMesh F.M j (idx F z j)))
    (h2 : dist y (lat gT.gridMesh F.M j' (idx F z j')) < 5 * rr F.M j') : False := by
  have a := idx_near F z j; have a' := idx_near F z j'
  rw [← dist_eq_norm] at a a'
  have t := dist_triangle4 y (lat gT.gridMesh F.M j' (idx F z j')) z (lat gT.gridMesh F.M j (idx F z j))
  rw [dist_comm z] at t
  have hs := rr_small F h; have hr := rr_pos F.hM2 j'
  have hm : gT.gridMesh = 1 / 100 := rfl
  have e1 : ∀ x : ℝ, gT.gridMesh * x = 1 / 100 * x := fun x => by rw [hm]
  rw [e1] at a a'
  linarith

theorem one_label {W : Window} {p : LocalPair W} {N r j l l' : ℕ} {n : ℤ × ℤ} (h : Al F p (cd F.k0 j n (lb F N r l)))
    (h' : Al F p (cd F.k0 j n (lb F N r l'))) : l = l' := by
  have hw : 0 < F.w := mul_pos (by exact_mod_cast F.hq) (Real.log_pos (by norm_num))
  have h1 := h.2; have h2 := h'.2
  rw [shell_cd] at h1 h2
  simp only at h1 h2
  have e : ∀ l, labelHeight gT.displacement (lb F N r l) = (F.P N r).u l := fun l => F.lab_eq N r l
  rw [e, abs_le] at h1 h2
  have e' : ∀ l, (F.P N r).u l = (F.P N r).u0 + F.w * l := fun l => rfl
  rw [e'] at h1 h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h3 | h3
  · have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h3
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h3
    nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem act_eq (c : GridCode) : I01.actualShell c = gridShell gT c := rfl

theorem DD_disj {W : Window} {T : Set (LocalPair Uw)} {N r : ℕ} {G : Finset ℤ} {ρ : ℝ} {k : ℕ} {z : ℂ} {p : LocalPair W} :
    ∀ c ∈ DD F T N r G ρ k z p, ∀ c' ∈ DD F T N r G ρ k z p, c ≠ c' → Disjoint (P546.trialAnnulus c) (P546.trialAnnulus c') := by
  intro c hc c' hc' hne
  obtain ⟨hc1, hc2, -⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc1', hc2', -⟩ := Finset.mem_filter.1 hc'
  obtain ⟨j, -, -, l, -, -, rfl⟩ := (mem_CD F).1 hc1
  obtain ⟨j', -, -, l', -, -, rfl⟩ := (mem_CD F).1 hc1'
  refine disjoint_left.2 fun y hy hy' => ?_
  unfold P546.trialAnnulus at hy hy'
  rw [act_eq, shell_cd] at hy hy'
  rcases lt_trichotomy j j' with h | h | h
  · exact apart F z h hy.1 hy'.2
  · subst h; exact hne (by rw [one_label F hc2 hc2'])
  · exact apart F z h hy'.1 hy.2

end CriticalFK.P1744
