import CriticalFK.P1227Swap
import CriticalFK.P1227Same

/-! P1227: thinning. The first entry in the start window is put at the target; what the board shows does not see the places of the kept entries inside of
their windows. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P652

/-- The first index in the start window. -/
def lead (lo hi : ℝ) (x : ℕ → ℝ) : ℕ := sInf {n | x n ∈ Ioo lo hi}
/-- The list with another target. -/
def hat (lo hi u : ℝ) (x : ℕ → ℝ) : ℕ → ℝ := Function.update x (lead lo hi x) u

theorem measurable_lead (lo hi : ℝ) : Measurable (lead lo hi) := measurable_least fun n => measurable_pi_apply n measurableSet_Ioo

theorem measurable_hat (lo hi : ℝ) : Measurable fun p : (ℕ → ℝ) × ℝ => hat lo hi p.2 p.1 :=
  P564.measurable_varying (f := fun (p : (ℕ → ℝ) × ℝ) n => Function.update p.1 n p.2) (fun n => P660.measurable_update n)
    ((measurable_lead lo hi).comp measurable_fst)

/-- A uniform point of the start window. -/
def aimLaw (lo hi : ℝ) : Measure ℝ := (I01.seedLaw (Ioo lo hi))⁻¹ • I01.seedLaw.restrict (Ioo lo hi)

theorem seed_ne {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1) : I01.seedLaw (Ioo lo hi) ≠ 0 := by
  rw [seed_Ioo h0 h2]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'

theorem aim_prob {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1) : IsProbabilityMeasure (aimLaw lo hi) :=
  ⟨by unfold aimLaw; rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel (seed_ne h0 h1 h2) (measure_ne_top _ _)]⟩

theorem hat_one {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1) (n : ℕ) {G : Set (ℕ → ℝ)} (hG : MeasurableSet G) :
    (listLaw.prod (aimLaw lo hi)) {p | p.1 n ∈ Ioo lo hi ∧ Function.update p.1 n p.2 ∈ G} = listLaw {x | x n ∈ Ioo lo hi ∧ x ∈ G} := by
  have := aim_prob h0 h1 h2
  have mu : Measurable fun p : (ℕ → ℝ) × ℝ => Function.update p.1 n p.2 := P660.measurable_update n
  have mC : MeasurableSet {x : ℕ → ℝ | x n ∈ Ioo lo hi} := measurable_pi_apply n measurableSet_Ioo
  have hr := P660.resample_one I01.seedLaw n
  change (listLaw.prod _).map _ = listLaw at hr
  have mup : ∀ u, Measurable fun x : ℕ → ℝ => Function.update x n u := fun u => mu.comp measurable_prodMk_right
  have key : ∀ u, listLaw {x | x n ∈ Ioo lo hi ∧ Function.update x n u ∈ G} = I01.seedLaw (Ioo lo hi) * listLaw {x | Function.update x n u ∈ G} := fun u => by
    have m1 : MeasurableSet {x : ℕ → ℝ | x n ∈ Ioo lo hi ∧ Function.update x n u ∈ G} := mC.inter (mup u hG)
    conv_lhs => rw [← hr]
    rw [Measure.map_apply mu m1]
    have : (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 n p.2) ⁻¹' {x | x n ∈ Ioo lo hi ∧ Function.update x n u ∈ G} =
        {x | Function.update x n u ∈ G} ×ˢ Ioo lo hi := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, Function.update_self, Function.update_idem, mem_prod]; tauto
    rw [this, Measure.prod_prod, mul_comm]
  have mF : Measurable fun u => listLaw {x | Function.update x n u ∈ G} := measurable_measure_prodMk_right (mu hG)
  have m2 : MeasurableSet {p : (ℕ → ℝ) × ℝ | p.1 n ∈ Ioo lo hi ∧ Function.update p.1 n p.2 ∈ G} := (measurable_fst mC).inter (mu hG)
  rw [Measure.prod_apply_symm m2]
  change ∫⁻ u, listLaw {x | x n ∈ Ioo lo hi ∧ Function.update x n u ∈ G} ∂aimLaw lo hi = _
  simp only [key]
  rw [lintegral_const_mul _ mF]
  unfold aimLaw
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (seed_ne h0 h1 h2) (measure_ne_top _ _), one_mul]
  conv_rhs => rw [← hr]
  have m3 : MeasurableSet {x : ℕ → ℝ | x n ∈ Ioo lo hi ∧ x ∈ G} := mC.inter hG
  rw [Measure.map_apply mu m3, Measure.prod_apply_symm (mu m3), ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioo lo hi
  · rw [indicator_of_mem hu]; congr 1; ext x; simp [hu.1, hu.2]
  · rw [indicator_of_notMem hu]
    have : (fun x : ℕ → ℝ => (x, u)) ⁻¹' ((fun p : (ℕ → ℝ) × ℝ => Function.update p.1 n p.2) ⁻¹' {x | x n ∈ Ioo lo hi ∧ x ∈ G}) = ∅ := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, Function.update_self, hu, false_and, mem_empty_iff_false]
    rw [this, measure_empty]

/-- **The target may be drawn again.** -/
theorem hat_law {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1) :
    MeasurePreserving (fun p : (ℕ → ℝ) × ℝ => hat lo hi p.2 p.1) (listLaw.prod (aimLaw lo hi)) listLaw := by
  have := aim_prob h0 h1 h2
  have m := measurable_hat lo hi
  refine ⟨m, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply m hB, P910.split_count _ (m hB).nullMeasurableSet ((measurable_lead lo hi).comp measurable_fst),
    P910.split_count listLaw hB.nullMeasurableSet (measurable_lead lo hi)]
  refine tsum_congr fun n => ?_
  let E : Set (ℕ → ℝ) := {x | ∀ k < n, x k ∉ Ioo lo hi}
  have mE : MeasurableSet E := by
    have : E = ⋂ k, ⋂ _ : k < n, (fun x : ℕ → ℝ => x k) ⁻¹' (Ioo lo hi)ᶜ := by ext x; simp [E]
    rw [this]; exact .iInter fun k => .iInter fun _ => measurable_pi_apply k measurableSet_Ioo.compl
  have hl : ∀ x, Dense' x → (lead lo hi x = n ↔ x n ∈ Ioo lo hi ∧ x ∈ E) := fun x hx => by
    have hn : {k | x k ∈ Ioo lo hi}.Nonempty := hx lo hi h0 h1 h2
    constructor
    · rintro rfl
      exact ⟨Nat.sInf_mem hn, fun k hk hk' => Nat.notMem_of_lt_sInf hk hk'⟩
    · rintro ⟨h3, h4⟩
      exact le_antisymm (Nat.sInf_le h3) (not_lt.1 fun h => h4 _ h (Nat.sInf_mem hn))
  have hE : ∀ x u, Function.update x n u ∈ E ↔ x ∈ E := fun x u =>
    forall₂_congr fun k hk => by rw [Function.update_of_ne hk.ne]
  refine Eq.trans (measure_congr ?_) ((hat_one h0 h1 h2 n (mE.inter hB)).trans (measure_congr ?_))
  · have hd : ∀ᵐ p ∂listLaw.prod (aimLaw lo hi), Dense' p.1 := Measure.quasiMeasurePreserving_fst.ae dense_ae
    filter_upwards [hd] with p hp
    refine propext ?_
    change (lead lo hi p.1 = n ∧ hat lo hi p.2 p.1 ∈ B) ↔ (p.1 n ∈ Ioo lo hi ∧ (Function.update p.1 n p.2 ∈ E ∧ Function.update p.1 n p.2 ∈ B))
    rw [hE, ← and_assoc, ← hl _ hp]
    refine and_congr_right fun h => ?_
    unfold hat; rw [h]
  · filter_upwards [dense_ae] with x hx
    refine propext ?_
    change (x n ∈ Ioo lo hi ∧ (x ∈ E ∧ x ∈ B)) ↔ (lead lo hi x = n ∧ x ∈ B)
    rw [hl x hx, and_assoc]

/-! The board. -/

/-- What the board shows (compare `P909.limitBoard`). -/
def reveal (c : ℕ → Coord) (x : ℕ → ℝ) (j : ℕ) : ℕ × ℝ := if tag c (x j) = 0 then (0, x j) else (tag c (x j), 0)

theorem measurable_reveal : Measurable fun q : (ℕ → Coord) × (ℕ → ℝ) => reveal q.1 q.2 := by
  refine Measurable.of_eval fun j => ?_
  have h1 : Measurable fun q : (ℕ → Coord) × (ℕ → ℝ) => tag q.1 (q.2 j) :=
    measurable_tag.comp (show Measurable fun q : (ℕ → Coord) × (ℕ → ℝ) => (q.1, q.2 j) by fun_prop)
  exact Measurable.ite (h1 (measurableSet_singleton 0)) (by fun_prop) (h1.prodMk measurable_const)

/-- The list of an inherited child: `U` outside of its window, the kept entries of `x`, in their order, inside. -/
def keep (c : Coord) (x U : ℕ → ℝ) (k : ℕ) : ℝ :=
  if U k ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1) then
    ownC c (x (slot (fun j => x j ∈ Ioo c.2.1 c.2.2.1) (cnt (fun j => U j ∈ Ioo (ownC c c.2.1) (ownC c c.2.2.1)) k)))
  else U k

theorem measurable_ownC {X : Type} [MeasurableSpace X] {c : X → Coord} {p : X → ℝ} (hc : Measurable c) (hp : Measurable p) :
    Measurable fun x => ownC (c x) (p x) := measurable_own.comp (hc.prodMk hp)

theorem measurable_keep : Measurable fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => keep q.1 q.2.1 q.2.2 := by
  have ha : Measurable fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => ownC q.1 q.1.2.1 := measurable_ownC measurable_fst (by fun_prop)
  have hb : Measurable fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => ownC q.1 q.1.2.2.1 := measurable_ownC measurable_fst (by fun_prop)
  have h1 : ∀ k, MeasurableSet {q : Coord × (ℕ → ℝ) × (ℕ → ℝ) | q.2.2 k ∈ Ioo (ownC q.1 q.1.2.1) (ownC q.1 q.1.2.2.1)} := fun k =>
    (measurableSet_lt ha (show Measurable fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => q.2.2 k by fun_prop)).inter
      (measurableSet_lt (show Measurable fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => q.2.2 k by fun_prop) hb)
  have h2 : ∀ k, MeasurableSet {q : Coord × (ℕ → ℝ) × (ℕ → ℝ) | q.2.1 k ∈ Ioo q.1.2.1 q.1.2.2.1} := fun k =>
    (measurableSet_lt (f := fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => q.1.2.1) (g := fun q => q.2.1 k) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun q : Coord × (ℕ → ℝ) × (ℕ → ℝ) => q.2.1 k) (g := fun q => q.1.2.2.1) (by fun_prop) (by fun_prop))
  refine Measurable.of_eval fun k => Measurable.ite (h1 k) ?_ (by fun_prop)
  have h3 := P564.measurable_varying (f := fun (q : Coord × (ℕ → ℝ) × (ℕ → ℝ)) n => slot (fun j => q.2.1 j ∈ Ioo q.1.2.1 q.1.2.2.1) n)
    (measurable_slot h2) (measurable_count (p := fun (q : Coord × (ℕ → ℝ) × (ℕ → ℝ)) j => q.2.2 j ∈ Ioo (ownC q.1 q.1.2.1) (ownC q.1 q.1.2.2.1)) h1 k)
  exact measurable_ownC measurable_fst (P564.measurable_varying (f := fun (q : Coord × (ℕ → ℝ) × (ℕ → ℝ)) n => q.2.1 n) (fun n => by fun_prop) h3)

section thin
variable {c : ℕ → Coord} {lo hi u : ℝ} (hc : Board c lo hi u)
include hc

theorem hat_infinite {x : ℕ → ℝ} (hx : Dense' x) {i : ℕ} (hi' : (c i).1 = []) : {j | hat lo hi u x j ∈ Ioo (c i).2.1 (c i).2.2.1}.Infinite := by
  refine ((hx.infinite (hc.pos i hi') (hc.lt i hi') (hc.le i hi')).sdiff (finite_singleton (lead lo hi x))).mono fun j hj => ?_
  change Function.update x _ u j ∈ Ioo (c i).2.1 (c i).2.2.1
  rw [Function.update_of_ne hj.2]; exact hj.1

theorem swap_kept {s r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (i : ℕ) : Kept (c i) (swap c s r) ↔ Kept (c i) s := by
  unfold swap
  by_cases h : tag c s = 0
  · rw [ite_eq_left h]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 : Kept (c m) s := kept_tag hm
    rw [ite_eq_right h, hm, Nat.succ_sub_one]
    have h2 : Kept (c m) ((c m).2.1 + ((c m).2.2.1 - (c m).2.1) * r) := by
      have h3 : 0 < (c m).2.2.1 - (c m).2.1 := sub_pos.2 (hc.lt m h1.1)
      refine ⟨h1.1, ?_, ?_⟩
      · have := mul_pos h3 hr.1; linarith
      · have := mul_lt_mul_of_pos_left hr.2 h3; linarith
    constructor
    · intro h4; rw [hc.wins.2 i m _ h4 h2]; exact h1
    · intro h4; rw [hc.wins.2 i m _ h4 h1]; exact h2

theorem swap_range {s r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : swap c s r ∈ Ioo lo hi ↔ s ∈ Ioo lo hi := by
  by_cases h : tag c s = 0
  · unfold swap; rw [ite_eq_left h]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 : Kept (c m) s := kept_tag hm
    have h2 := (swap_kept hc hr m).2 h1
    have h3 := Ioo_subset_Ioo (hc.sub m h1.1).1 (hc.sub m h1.1).2
    exact ⟨fun _ => h3 h1.2, fun _ => h3 h2.2⟩

theorem lead_swap {x t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) : lead lo hi (swapList c x t) = lead lo hi x := by
  unfold lead swapList; simp only [swap_range hc (ht _)]

theorem hat_kept {x t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) (i j : ℕ) :
    Kept (c i) (hat lo hi u (swapList c x t) j) ↔ Kept (c i) (hat lo hi u x j) := by
  unfold hat; rw [lead_swap hc ht]
  by_cases hj : j = lead lo hi x
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact swap_kept hc (ht j) i

theorem hat_tag {x t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    tag c (hat lo hi u (swapList c x t) j) = tag c (hat lo hi u x j) := by
  unfold tag; simp only [hat_kept hc ht]

/-- The board does not see the places inside of the windows. -/
theorem reveal_swap {x t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) : reveal c (hat lo hi u (swapList c x t)) = reveal c (hat lo hi u x) := by
  funext j
  unfold reveal
  rw [hat_tag hc ht]
  by_cases h : tag c (hat lo hi u x j) = 0
  · rw [ite_eq_left h, ite_eq_left h]
    congr 1
    unfold hat at h ⊢; rw [lead_swap hc ht]
    by_cases hj : j = lead lo hi x
    · subst hj; simp
    · rw [Function.update_of_ne hj] at h ⊢
      rw [Function.update_of_ne hj]
      unfold swapList swap; rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The kept entries are the numbers `t`. -/
theorem keep_swap {x t : ℕ → ℝ} (hx : Dense' x) (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) {i : ℕ} (hi' : (c i).1 = []) (U : ℕ → ℝ) :
    keep (c i) (hat lo hi u (swapList c x t)) U =
      mix (ownC (c i) (c i).2.1) (ownC (c i) (c i).2.2.1) (fun n => t (slot (fun j => hat lo hi u x j ∈ Ioo (c i).2.1 (c i).2.2.1) n)) U := by
  have e : ∀ j, hat lo hi u (swapList c x t) j ∈ Ioo (c i).2.1 (c i).2.2.1 ↔ hat lo hi u x j ∈ Ioo (c i).2.1 (c i).2.2.1 := fun j =>
    ⟨fun h => ((hat_kept hc ht i j).1 ⟨hi', h⟩).2, fun h => ((hat_kept hc ht i j).2 ⟨hi', h⟩).2⟩
  funext k
  unfold keep mix
  simp only [e]
  refine if_congr Iff.rfl ?_ rfl
  generalize cnt _ k = n
  have h1 := Nat.nth_mem_of_infinite (hat_infinite hc hx hi') n
  rw [slot_eq (hat_infinite hc hx hi')]
  set j := Nat.nth (fun j => hat lo hi u x j ∈ Ioo (c i).2.1 (c i).2.2.1) n
  have hj : j ≠ lead lo hi x := fun h => by
    rw [h] at h1; simp only [hat, Function.update_self] at h1; exact hc.free i hi' h1
  have h2 : hat lo hi u (swapList c x t) j = (c i).2.1 + ((c i).2.2.1 - (c i).2.1) * t j := by
    simp only [hat, Function.update_of_ne hj] at h1
    unfold hat; rw [lead_swap hc ht, Function.update_of_ne hj]
    unfold swapList swap; rw [tag_kept hc.wins ⟨hi', h1⟩, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  rw [h2]; unfold ownC; ring

/-- The places of the kept entries are different for different children. -/
theorem slot_inj {x : ℕ → ℝ} (hx : Dense' x) : Function.Injective fun p : ℕ × ℕ =>
    (if (c p.1).1 = [] then .inl (slot (fun j => hat lo hi u x j ∈ Ioo (c p.1).2.1 (c p.1).2.2.1) p.2) else .inr p : ℕ ⊕ (ℕ × ℕ)) := by
  rintro ⟨i, n⟩ ⟨j, m⟩ h
  dsimp only at h
  by_cases h1 : (c i).1 = [] <;> by_cases h2 : (c j).1 = []
  · rw [ite_eq_left h1, ite_eq_left h2] at h
    have h := Sum.inl_injective h
    have i1 := hat_infinite hc hx h1
    have i2 := hat_infinite hc hx h2
    rw [slot_eq i1, slot_eq i2] at h
    have h3 : hat lo hi u x _ ∈ _ := Nat.nth_mem_of_infinite i1 n
    have h4 : hat lo hi u x _ ∈ _ := Nat.nth_mem_of_infinite i2 m
    rw [← h] at h4
    have hij : i = j := hc.wins.2 i j _ ⟨h1, h3⟩ ⟨h2, h4⟩
    subst hij
    rw [Nat.nth_injective i1 h]
  · rw [ite_eq_left h1, ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
  · rw [ite_eq_right h1, ite_eq_right h2] at h; exact Sum.inr_injective h

end thin

end CriticalFK.P1227
#print axioms CriticalFK.P1227.keep_swap
#print axioms CriticalFK.P1227.hat_law
