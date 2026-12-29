import CriticalFK.P1598Total

/-! P1598: product of the bounds of all steps: the words of the sweeps, a factor 1/(T P) and the slices for every
designated jump, a constant for every entered step, a factor below 1 for every other step. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks}

theorem callers_nodup (c : FiniteChartCode) : (callers c).Nodup := List.nodup_dedup _

theorem fin_callers (F : S12.Address → ℝ≥0∞) : ∏ i : Fin (cn c), F (ad c i) = ∏ a ∈ (callers c).toFinset, F a := by
  rw [List.prod_toFinset F (callers_nodup c), ← fin_prod_eq]

/-- Places of all steps which the chart sees. -/
def Pl (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Finset (Σ _ : S12.Address, ℕ) :=
  (callers c).toFinset.sigma fun a => Finset.range (stopStep c x P m a)

theorem mem_Pl {p : Σ _ : S12.Address, ℕ} : p ∈ Pl c x P m ↔ p.1 ∈ callers c ∧ p.2 < stopStep c x P m p.1 := by
  simp [Pl]

def Swp (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (p : Σ _ : S12.Address, ℕ) : Prop := ∃ i, InSweep c x P m p.1 p.2 i
def Jmp (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (p : Σ _ : S12.Address, ℕ) : Prop := AtJump c x P m p.1 p.2
def Ent (c : FiniteChartCode) (x : PalmSample) (p : Σ _ : S12.Address, ℕ) : Prop := p.2 ∈ entered c x p.1

/-- Number of designated jumps. -/
def nJ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℕ := ((Pl c x P m).filter (Jmp c x P m)).card

theorem sweep_val (G : Good c K P m x) (i : Fin c.key.schema.sweeps) :
    ∏ p ∈ Pl c x P m, (if InSweep c x P m p.1 p.2 i then swB c x p.1 p.2 i else 1) = sweepVal c x P m i := by
  obtain ⟨h1, h2, h3, h4⟩ := G.sweep_data i
  set l := (sw c x P m i).first
  set r := (sw c x P m i).last
  set a := (sR c i).address with ha
  let f : Item → ℝ≥0∞ := if c.sweepRetained i.val then mk else move
  have e1 : sweepVal c x P m i = ((sweepItems c x P m i).map f).prod := by
    unfold sweepVal; simp only [f]; split_ifs <;> rfl
  have e2 : (sweepItems c x P m i).map f = (List.range (r - l)).map fun u => f (stepAt c x a (l + u)) := by
    refine List.ext_getElem? fun u => ?_
    by_cases hu : u < r - l
    · have hin : InSweep c x P m a (l + u) i := ⟨rfl, Nat.le_add_right _ _, by omega⟩
      have h5 := (G.sweep_item hin h4).2
      rw [show l + u - (sw c x P m i).first = u from by omega] at h5
      rw [List.getElem?_map, h5, List.getElem?_map, List.getElem?_range hu]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [e1, e2, range_prod, ← Finset.prod_filter]
  refine (Finset.prod_nbij' (fun u => (⟨a, l + u⟩ : Σ _ : S12.Address, ℕ)) (fun p => p.2 - l) ?_ ?_ ?_ ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_range] at hu
    exact Finset.mem_filter.2 ⟨mem_Pl.2 ⟨h4, by change l + u < stopStep c x P m a; omega⟩, rfl, Nat.le_add_right _ _, by change l + u < r; omega⟩
  · rintro ⟨b, t⟩ hp
    obtain ⟨-, -, h5, h6⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_range]
    change l ≤ t at h5; change t < r at h6
    change t - l < _; omega
  · intro u _; exact Nat.add_sub_cancel_left _ _
  · rintro ⟨b, t⟩ hp
    obtain ⟨-, h7, h5, h6⟩ := Finset.mem_filter.1 hp
    change l ≤ t at h5; change (sR c i).address = b at h7
    simp only [Nat.add_sub_cancel' h5, ha, h7]
  · intro u _
    simp only [f, swB]; split_ifs <;> rfl

theorem jump_slices (G : Good c K P m x) (F : Fin c.key.schema.chunks → ℝ≥0∞) :
    ∏ p ∈ (Pl c x P m).filter (Jmp c x P m), ∏ j ∈ ringAt c x P m p.1 p.2, F j =
      ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), F j := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := (Pl c x P m).filter (Jmp c x P m))
    (g := fun j => (⟨(cR c j).address, (sl c x P m j).first⟩ : Σ _ : S12.Address, ℕ))]
  · refine Finset.prod_congr rfl fun p _ => Finset.prod_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    obtain ⟨a, t⟩ := p
    simp only [ringAt, Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.injEq, heq_eq_eq]
  · intro j hj
    have hj := (Finset.mem_filter.1 hj).2
    obtain ⟨e, -, -, h1, h2, h3⟩ := G.jump_data (c_spec j).1 hj
    refine Finset.mem_filter.2 ⟨mem_Pl.2 ⟨h3, ?_⟩, cI c j, cR c j, (c_spec j).1, hj, rfl, rfl⟩
    change (pc c x P m (cI c j) (cR c j)).first < stopStep c x P m (cR c j).address
    omega

theorem slices_split (F : Fin c.key.schema.chunks → ℝ≥0∞) :
    (∏ j ∈ ringCentral c, F j) * ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), F j = ∏ j, F j := by
  have : Finset.univ.filter (fun j => (cR c j).isJump = true) = Finset.univ.filter fun j => ¬ ∃ t u, cR c j = .central t u := by
    refine Finset.filter_congr fun j _ => ?_
    constructor
    · rintro h ⟨t, u, h1⟩; rw [h1] at h; cases h
    · intro h; exact (chunk_cases (c_spec j).2.1).resolve_left h
  rw [this]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

/-- Number of forgotten steps. -/
theorem count_steps (G : Good c K P m x) : ∑ i : Fin (cn c), stopStep c x P m (ad c i) ≤
    keySteps c (rawChartKey c x P m) + nJ c x P m + cn c * cn c +
      ((Pl c x P m).filter fun p => ¬ Swp c x P m p ∧ ¬ Jmp c x P m p ∧ ¬ Ent c x p).card := by
  have h0 : ∑ i : Fin (cn c), stopStep c x P m (ad c i) = (Pl c x P m).card := by
    rw [Pl, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [List.sum_toFinset _ (callers_nodup c), ← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (callers c) (stopStep c x P m))
  have h1 : ((Pl c x P m).filter (Swp c x P m)).card ≤ keySteps c (rawChartKey c x P m) := by
    have hsub : (Pl c x P m).filter (Swp c x P m) ⊆ Finset.univ.biUnion fun i : Fin c.key.schema.sweeps =>
        (Finset.Ico (sw c x P m i).first (sw c x P m i).last).image fun t => (⟨(sR c i).address, t⟩ : Σ _ : S12.Address, ℕ) := by
      rintro ⟨a, t⟩ hp
      obtain ⟨-, i, h1, h2, h3⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨h2, h3⟩, ?_⟩⟩
      change (sR c i).address = a at h1
      rw [h1]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_))
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Ico, P562.raw_key_word, List.length_map]
    have h2 := (G.sweep_data i).2.2.1
    rw [← h2, actual_items, List.length_map]
  have h2 : ((Pl c x P m).filter (Ent c x)).card ≤ cn c * cn c := by
    have hsub : (Pl c x P m).filter (Ent c x) ⊆ (callers c).toFinset.sigma fun a => (entered c x a).toFinset := by
      rintro ⟨a, t⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_sigma.2 ⟨List.mem_toFinset.2 (mem_Pl.1 h1).1, List.mem_toFinset.2 h2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (cn c) fun a _ => ?_).trans ?_
    · refine (List.toFinset_card_le _).trans ?_
      unfold entered; exact List.length_filterMap_le _ _
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  rw [h0]
  have hsub : Pl c x P m ⊆ (((Pl c x P m).filter (Swp c x P m) ∪ (Pl c x P m).filter (Jmp c x P m)) ∪ (Pl c x P m).filter (Ent c x)) ∪
      (Pl c x P m).filter fun p => ¬ Swp c x P m p ∧ ¬ Jmp c x P m p ∧ ¬ Ent c x p := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, hp, true_and]
    tauto
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le ((Pl c x P m).filter (Swp c x P m) ∪ (Pl c x P m).filter (Jmp c x P m)) ((Pl c x P m).filter (Ent c x))
  have h5 := Finset.card_union_le ((Pl c x P m).filter (Swp c x P m)) ((Pl c x P m).filter (Jmp c x P m))
  unfold nJ
  omega

theorem ent_card : ((Pl c x P m).filter (Ent c x)).card ≤ cn c * cn c := by
  have hsub : (Pl c x P m).filter (Ent c x) ⊆ (callers c).toFinset.sigma fun a => (entered c x a).toFinset := by
    rintro ⟨a, t⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_sigma.2 ⟨List.mem_toFinset.2 (mem_Pl.1 h1).1, List.mem_toFinset.2 h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ (cn c) fun a _ => ?_).trans ?_
  · refine (List.toFinset_card_le _).trans ?_
    unfold entered; exact List.length_filterMap_le _ _
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-- **Product over all steps.** -/
theorem prod_steps (G : Good c K P m x) {D D' : ℝ} (hD' : 1 ≤ D') :
    ∏ i : Fin (cn c), ∏ t ∈ Finset.range (stopStep c x P m (ad c i)), stB c x K P m D D' (ad c i) t ≤
      (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) *
      (jumpB D P ^ nJ c x P m * ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), cv c x K P m j) *
      ENNReal.ofReal D' ^ (cn c * cn c) *
      ENNReal.ofReal (18/25) ^ ((Pl c x P m).filter fun p => ¬ Swp c x P m p ∧ ¬ Jmp c x P m p ∧ ¬ Ent c x p).card := by
  have h1 : ∀ p ∈ Pl c x P m, stB c x K P m D D' p.1 p.2 ≤
      (∏ i, if InSweep c x P m p.1 p.2 i then swB c x p.1 p.2 i else 1) *
      (if Jmp c x P m p then jumpB D P * ∏ j ∈ ringAt c x P m p.1 p.2, cv c x K P m j else 1) *
      (if Ent c x p then ENNReal.ofReal D' else 1) *
      (if ¬ Swp c x P m p ∧ ¬ Jmp c x P m p ∧ ¬ Ent c x p then ENNReal.ofReal (18/25) else 1) := by
    rintro ⟨a, t⟩ hp
    have hE : (1:ℝ≥0∞) ≤ if Ent c x ⟨a, t⟩ then ENNReal.ofReal D' else 1 := by
      split_ifs
      · exact ENNReal.one_le_ofReal.2 hD'
      · exact le_rfl
    unfold stB
    by_cases hs : ∃ i, InSweep c x P m a t i
    · have hs' : Swp c x P m ⟨a, t⟩ := hs
      have hj : ¬ Jmp c x P m ⟨a, t⟩ := by obtain ⟨i, hi⟩ := hs; exact G.sweep_jump hi
      rw [dite_eq_left hs]
      simp only [hs', hj, not_true_eq_false, false_and, ite_false, mul_one]
      rw [Finset.prod_eq_single hs.choose (fun j _ hj => ite_eq_right fun h => hj (G.sweep_unique h hs.choose_spec)) (by simp),
        ite_eq_left hs.choose_spec]
      exact le_mul_of_one_le_right' hE
    · have hs' : ¬ Swp c x P m ⟨a, t⟩ := hs
      have e : ∏ i, (if InSweep c x P m a t i then swB c x a t i else 1) = 1 :=
        Finset.prod_eq_one fun i _ => ite_eq_right fun h => hs ⟨i, h⟩
      rw [dite_eq_right hs]
      dsimp only
      rw [e, one_mul]
      by_cases hj : AtJump c x P m a t
      · have hj' : Jmp c x P m ⟨a, t⟩ := hj
        rw [ite_eq_left hj]
        simp only [hj', not_true_eq_false, false_and, and_false, ite_true, ite_false, mul_one]
        exact le_mul_of_one_le_right' hE
      · have hj' : ¬ Jmp c x P m ⟨a, t⟩ := hj
        rw [ite_eq_right hj]
        simp only [hj', ite_false, one_mul]
        by_cases he : t ∈ entered c x a
        · have he' : Ent c x ⟨a, t⟩ := he
          rw [ite_eq_left he]
          simp only [he', not_true_eq_false, and_false, ite_true, ite_false, mul_one, le_refl]
        · have he' : ¬ Ent c x ⟨a, t⟩ := he
          rw [ite_eq_right he]
          simp only [hs', he', not_false_eq_true, and_self, ite_true, ite_false, one_mul, le_refl]
  rw [fin_callers fun a => ∏ t ∈ Finset.range (stopStep c x P m a), stB c x K P m D D' a t, Finset.prod_sigma']
  refine (Finset.prod_le_prod h1).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (le_of_eq ?_) (le_of_eq ?_)) ?_) (le_of_eq ?_)
  · rw [Finset.prod_comm, ← Fin.prod_univ_eq_prod_range (fun i => sweepVal c x P m i)]
    exact Finset.prod_congr rfl fun i _ => sweep_val G i
  · rw [← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_const, jump_slices G]; rfl
  · rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 hD') ent_card
  · rw [← Finset.prod_filter, Finset.prod_const]

theorem nJ_le : nJ c x P m ≤ (rq c).length := by
  have hsub : (Pl c x P m).filter (Jmp c x P m) ⊆ (Finset.range (rq c).length).image fun i =>
      (⟨(((rq c)[i]?).map (·.address)).getD [], (((rq c)[i]?).map fun r => (pc c x P m i r).first).getD 0⟩ : Σ _ : S12.Address, ℕ) := by
    rintro ⟨a, t⟩ hp
    obtain ⟨-, i, r, h1, -, h3, h4⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
    change r.address = a at h3; change (pc c x P m i r).first = t at h4
    simp only [h1, Option.map_some, Option.getD_some, h3, h4]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

end CriticalFK.P1598
