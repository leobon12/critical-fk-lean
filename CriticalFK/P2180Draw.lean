import CriticalFK.P2180Defs

/-! P2180: a drawing determines the branches: their orientation, their number and their limits. The values are those of the arcs and of the single slots, in the order of the ends (`P1647.values_eq`). In the wrong orientation a long
arc has as many values as slots. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2180
open I01

variable {P : ℕ → ℝ} {S T : ℕ → List (ℕ × ℕ)} {σ : Bool} {A : Finset Arc} {X : Finset ℝ}

theorem sg_cases (σ : Bool) : sg σ = 1 ∨ sg σ = -1 := by cases σ <;> simp [sg]

theorem Lim.sub {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') : Lim P (fun n => y n - y' n) (l - l') := by
  refine (Tendsto.sub h h').congr fun n => ?_
  push_cast; ring

/-- Different limits are far apart. -/
theorem Lim.lt (hP : Tendsto P atTop atTop) {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') (hl : l < l') : ∀ᶠ n in atTop, y n < y' n := by
  filter_upwards [(Tendsto.eventually_lt h h' hl), hP.eventually_gt_atTop 0] with n h1 h2
  exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1

theorem Lim.big (hP : Tendsto P atTop atTop) {y y' : ℕ → ℤ} {l l' : ℝ} (h : Lim P y l) (h' : Lim P y' l') (hl : l < l') (N : ℤ) : ∀ᶠ n in atTop, y n + N < y' n := by
  have h1 : Lim P (fun n => y n + N) l := by
    have : Tendsto (fun n => (N : ℝ) / P n) atTop (𝓝 0) := hP.const_div_atTop _
    have := Tendsto.add h this
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast; ring
  exact h1.lt hP h' hl

/-- Arcs and single slots together. -/
abbrev Idx (A : Finset Arc) (X : Finset ℝ) := {a // a ∈ A} ⊕ {x // x ∈ X}

def endAt : Idx A X → ℝ
  | .inl a => a.1.2.1
  | .inr x => x.1

/-- Limit of the value. -/
def valAt (σ : Bool) : Idx A X → ℝ
  | .inl a => a.1.2.2
  | .inr x => -((sg σ : ℝ) * x.1)

theorem Drawn.end_inj (D : Drawn P S T σ A X) {i j : Idx A X} (h : endAt i = endAt j) : i = j := by
  rcases i with ⟨a,ha⟩ | ⟨x,hx⟩ <;> rcases j with ⟨a',ha'⟩ | ⟨x',hx'⟩
  · cases D.ends a ha a' ha' h; rfl
  · exact ((D.lone a ha x' hx').2 h).elim
  · exact ((D.lone a' ha' x hx).2 h.symm).elim
  · cases (show x = x' from h); rfl

theorem Drawn.val_inj (D : Drawn P S T σ A X) {i j : Idx A X} (h : valAt σ i = valAt σ j) : i = j := by
  rcases i with ⟨a,ha⟩ | ⟨x,hx⟩ <;> rcases j with ⟨a',ha'⟩ | ⟨x',hx'⟩
  · cases D.offsets a ha a' ha' h; rfl
  · exact ((D.lone a ha x' hx').1 h).elim
  · exact ((D.lone a' ha' x hx).1 h.symm).elim
  · have h : -((sg σ : ℝ) * x) = -((sg σ : ℝ) * x') := h
    have : x = x' := by rcases sg_cases σ with e | e <;> rw [e] at h <;> push_cast at h <;> linarith
    cases this; rfl

/-- The order in which the values stand in the list: by their ends. -/
def order (A : Finset Arc) (X : Finset ℝ) : List (Idx A X) := (Finset.univ : Finset (Idx A X)).toList.mergeSort fun i j => decide (endAt i ≤ endAt j)

theorem mem_order (i : Idx A X) : i ∈ order A X := (List.mergeSort_perm _ _).mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ i))

theorem length_order : (order A X).length = A.card + X.card := by
  rw [order, (List.mergeSort_perm _ _).length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

theorem Drawn.order_sorted (D : Drawn P S T σ A X) : (order A X).Pairwise fun i j => endAt i < endAt j := by
  have h1 : (order A X).Pairwise fun i j => decide (endAt i ≤ endAt j) = true := by
    refine List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _
    · simp only [decide_eq_true_eq] at *; exact h.trans h'
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have h2 : (order A X).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  exact (h1.and h2).imp fun {i j} h => lt_of_le_of_ne (of_decide_eq_true h.1) fun e => h.2 (D.end_inj e)

/-- Values of one slot, for the numbers in the list only. -/
def g (S T : List (ℕ × ℕ)) (τ : ℤ) (a : ℕ × ℕ) : List ℤ := if a ∈ S then (T.filter fun b => b.1 = a.1).map fun b => (b.2 : ℤ) - τ * (a.2 : ℤ) else []

theorem values_g (S T : List (ℕ × ℕ)) (rev : Bool) : transportValues S T rev = (S.flatMap (g S T (sg rev))).dedup := by
  unfold transportValues
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  unfold g sg; rw [ite_eq_left ha]

theorem mem_g {S T : List (ℕ × ℕ)} {τ : ℤ} {a : ℕ × ℕ} {z : ℤ} : z ∈ g S T τ a ↔ a ∈ S ∧ ∃ b, (a.1,b) ∈ T ∧ z = (b : ℤ) - τ * a.2 := by
  unfold g
  split_ifs with h
  · simp only [h, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v,b⟩,⟨h1,h2⟩,rfl⟩; exact ⟨b,by dsimp only at h2; rw [← h2]; exact h1,rfl⟩
    · rintro ⟨b,h1,rfl⟩; exact ⟨_,⟨h1,rfl⟩,rfl⟩
  · simp [h]

/-- **The values of a drawing**, in the orientation of the arcs. -/
theorem Drawn.values (D : Drawn P S T σ A X) (hP : Tendsto P atTop atTop) (hS : ∀ n, (S n).Pairwise fun a b => a.2 < b.2) :
    ∃ c : Idx A X → ℕ → ℤ, (∀ i, Lim P (c i) (valAt σ i)) ∧ ∀ᶠ n in atTop, transportValues (S n) (T n) σ = (order A X).map (c · n) := by
  obtain ⟨lo,hi,c,z,h1,h2,h0,h3⟩ := D.read
  let lo' : Idx A X → ℕ → ℤ := Sum.elim (fun a => lo a.1) fun x => z x.1
  let hi' : Idx A X → ℕ → ℤ := Sum.elim (fun a => hi a.1) fun x n => z x.1 n + 1
  let c' : Idx A X → ℕ → ℤ := Sum.elim (fun a => c a.1) fun x n => - (sg σ * z x.1 n)
  have one0 : Tendsto (fun n => (1 : ℝ) / P n) atTop (𝓝 0) := hP.const_div_atTop _
  have lc : ∀ i, Lim P (c' i) (valAt σ i) := by
    rintro (⟨a,ha⟩ | ⟨x,hx⟩)
    · exact (h1 a ha).2.2
    · refine ((Tendsto.const_mul (sg σ : ℝ) (h2 x hx)).neg).congr fun n => ?_
      simp only [c', Sum.elim_inr]; push_cast; ring
  have lh : ∀ i, Lim P (hi' i) (endAt i) := by
    rintro (⟨a,ha⟩ | ⟨x,hx⟩)
    · exact (h1 a ha).2.1
    · have := Tendsto.add (h2 x hx) one0
      rw [add_zero] at this
      refine this.congr fun n => ?_
      simp only [hi', Sum.elim_inr]; push_cast; ring
  refine ⟨c',lc,?_⟩
  have e1 : ∀ᶠ n in atTop, ∀ i, lo' i n < hi' i n := eventually_all.2 fun i => by
    rcases i with ⟨a,ha⟩ | ⟨x,hx⟩
    · exact (h1 a ha).1.lt hP (h1 a ha).2.1 (D.long a ha)
    · exact .of_forall fun n => by simp only [lo', hi', Sum.elim_inr]; omega
  have e2 : ∀ᶠ n in atTop, ∀ i j, i ≠ j → c' i n ≠ c' j n := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases hij : i = j
    · exact .of_forall fun n h => (h hij).elim
    · rcases lt_or_gt_of_ne (fun e => hij (D.val_inj e) : valAt σ i ≠ valAt σ j) with h | h
      · exact ((lc i).lt hP (lc j) h).mono fun n h _ => h.ne
      · exact ((lc j).lt hP (lc i) h).mono fun n h _ => h.ne'
  have e3 : ∀ᶠ n in atTop, ∀ i j : Idx A X, endAt i < endAt j → hi' i n < hi' j n := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases hij : endAt i < endAt j
    · exact ((lh i).lt hP (lh j) hij).mono fun n h _ => h
    · exact .of_forall fun n h => (hij h).elim
  filter_upwards [h0, h3, D.one, e1, e2, e3] with n k0 k3 k1 q1 q2 q3
  rw [values_g]
  refine P1647.values_eq (lo := (lo' · n)) (hi := (hi' · n)) (c := (c' · n)) ⟨fun d w => ?_,fun i _ => ?_⟩ (hS n) (fun a w hw w' hw' => ?_) ⟨fun a _ => q1 a,fun a _ => ⟨a,mem_order a,by simp only [P1647.pat]; omega⟩,?_⟩
  · constructor
    · rintro ⟨⟨v,d'⟩,ha,rfl,hw⟩
      obtain ⟨-,b,hb,rfl⟩ := mem_g.1 hw
      rcases (k3 d' b).1 ⟨v,ha,hb⟩ with ⟨a,ha,a1,a2,a3⟩ | ⟨x,hx,a1,a2⟩
      · exact ⟨.inl ⟨a,ha⟩,a1,a2,by simp only [c', Sum.elim_inl]; omega⟩
      · refine ⟨.inr ⟨x,hx⟩,?_,?_,?_⟩
        · simp only [lo', Sum.elim_inr]; omega
        · simp only [hi', Sum.elim_inr]; omega
        · simp only [c', Sum.elim_inr]; rw [a2, ← a1]; push_cast; ring
    · rintro ⟨i,a1,a2,rfl⟩
      have key : ∃ b : ℕ, Con (S n) (T n) d b ∧ c' i n = (b : ℤ) - sg σ * d := by
        rcases i with ⟨a,ha⟩ | ⟨x,hx⟩
        · have h := (k0.1 a ha).2 d a1 a2
          refine ⟨(c a n + sg σ * d).toNat,(k3 _ _).2 (.inl ⟨a,ha,a1,a2,Int.toNat_of_nonneg h⟩),?_⟩
          rw [Int.toNat_of_nonneg h]; simp only [c', Sum.elim_inl]; ring
        · have a1 : z x n ≤ d := a1
          have a2 : (d : ℤ) < z x n + 1 := a2
          have e : (d : ℤ) = z x n := by omega
          exact ⟨0,(k3 _ _).2 (.inr ⟨x,hx,e,rfl⟩),by simp only [c', Sum.elim_inr]; rw [e]; push_cast; ring⟩
      obtain ⟨b,⟨v,b1,b2⟩,b3⟩ := key
      exact ⟨_,b1,rfl,mem_g.2 ⟨b1,b,b2,b3⟩⟩
  · rcases i with ⟨a,ha⟩ | ⟨x,hx⟩
    · exact (k0.1 a ha).1
    · exact k0.2 x hx
  · obtain ⟨r1,b,r2,rfl⟩ := mem_g.1 hw
    obtain ⟨-,b',r3,rfl⟩ := mem_g.1 hw'
    rw [k1 a.2 b b' ⟨_,r1,r2⟩ ⟨_,r1,r3⟩]
  · refine D.order_sorted.imp fun {i j} hij => ?_
    have hne : i ≠ j := fun e => hij.ne (congrArg _ e)
    refine ⟨fun h => q2 i j hne ((P1647.same_iff _ _).1 h),j,q1 j,(P1647.same_iff _ _).2 rfl,fun a _ h => ?_⟩
    have := (P1647.same_iff _ _).1 h
    have e : a = i := by_contra fun h => q2 a i h this
    subst e
    exact q3 a j hij

theorem Drawn.any (D : Drawn P S T σ ∅ X) (τ : Bool) : Drawn P S T τ ∅ X := by
  obtain ⟨lo,hi,c,z,h1,h2,h0,h3⟩ := D.read
  refine ⟨⟨lo,hi,c,z,by simp,h2,h0.mono fun n h => ⟨by simp,h.2⟩,h3.mono fun n h d b => ?_⟩,D.one,by simp,by simp,by simp,by simp⟩
  rw [h]; simp

/-- In the wrong orientation there are many values. -/
theorem Drawn.wrong (D : Drawn P S T σ A X) (hP : Tendsto P atTop atTop) (hA : A.Nonempty) (N : ℕ) : ∀ᶠ n in atTop, N ≤ (transportValues (S n) (T n) (!σ)).length := by
  obtain ⟨lo,hi,c,z,h1,h2,h0,h3⟩ := D.read
  obtain ⟨a,ha⟩ := hA
  filter_upwards [h0, h3, (h1 a ha).1.big hP (h1 a ha).2.1 (D.long a ha) N] with n k0 k3 k4
  have hs : sg (!σ) = - sg σ := by cases σ <;> simp [sg]
  let f : ℕ → ℤ := fun r => c a n + 2 * sg σ * (lo a n + r)
  have hf : ((List.range N).map f) ⊆ transportValues (S n) (T n) (!σ) := by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hw
    have hr := List.mem_range.1 hr
    have l0 := (k0.1 a ha).1
    have h := (k0.1 a ha).2 (lo a n + r) (by omega) (by omega)
    have ed : (((lo a n + r).toNat : ℕ) : ℤ) = lo a n + r := Int.toNat_of_nonneg (by omega)
    obtain ⟨v,b1,b2⟩ := (k3 (lo a n + r).toNat (c a n + sg σ * (lo a n + r)).toNat).2 (.inl ⟨a,ha,by omega,by omega,by rw [ed]; exact Int.toNat_of_nonneg h⟩)
    rw [values_g, List.mem_dedup, List.mem_flatMap]
    refine ⟨_,b1,mem_g.2 ⟨b1,_,b2,?_⟩⟩
    rw [Int.toNat_of_nonneg h, hs]; dsimp only; rw [ed]; simp only [f]; ring
  have hn : ((List.range N).map f).Nodup := by
    refine List.Nodup.map (fun r r' h => ?_) List.nodup_range
    simp only [f] at h
    rcases sg_cases σ with e | e <;> rw [e] at h <;> omega
  simpa using (List.subperm_of_subset hn hf).length_le

/-- **Orientation, number and limits of the branches**, read from the drawing. -/
theorem Drawn.branches (D : Drawn P S T σ A X) (hP : Tendsto P atTop atTop) (hS : ∀ n, (S n).Pairwise fun a b => a.2 < b.2) :
    (∀ᶠ n in atTop, transportReversed (S n) (T n) = (if A.Nonempty then σ else false) ∧ (transportValues (S n) (T n) (transportReversed (S n) (T n))).length = A.card + X.card) ∧
    ∀ ρ : ℕ, Lim P (fun n => ((transportValues (S n) (T n) (transportReversed (S n) (T n)))[ρ]?).getD 0) ((((order A X)[ρ]?).map (valAt (if A.Nonempty then σ else false))).getD 0) := by
  have main : ∀ τ : Bool, Drawn P S T τ A X → (∀ᶠ n in atTop, transportReversed (S n) (T n) = τ) → (∀ᶠ n in atTop, transportReversed (S n) (T n) = τ ∧ (transportValues (S n) (T n) (transportReversed (S n) (T n))).length = A.card + X.card) ∧
      ∀ ρ : ℕ, Lim P (fun n => ((transportValues (S n) (T n) (transportReversed (S n) (T n)))[ρ]?).getD 0) ((((order A X)[ρ]?).map (valAt τ)).getD 0) := by
    intro τ D hτ
    obtain ⟨c,h1,h2⟩ := D.values hP hS
    refine ⟨?_,fun ρ => ?_⟩
    · filter_upwards [hτ, h2] with n k1 k2
      rw [k1, k2, List.length_map, length_order]; exact ⟨rfl,rfl⟩
    · have h3 : ∀ᶠ n in atTop, (((((order A X)[ρ]?).map (c · n)).getD 0 : ℤ) : ℝ) / P n = ((((transportValues (S n) (T n) (transportReversed (S n) (T n)))[ρ]?).getD 0 : ℤ) : ℝ) / P n := by
        filter_upwards [hτ, h2] with n k1 k2
        rw [k1, k2, List.getElem?_map]
      refine Tendsto.congr' h3 ?_
      cases (order A X)[ρ]? with
      | none => simp
      | some i => exact h1 i
  by_cases hA : A.Nonempty
  · rw [ite_eq_left hA]
    refine main σ D ?_
    obtain ⟨c,-,h2⟩ := D.values hP hS
    filter_upwards [h2, D.wrong hP hA ((order A X).length + 1)] with n k1 k2
    have k3 := congrArg List.length k1
    rw [List.length_map] at k3
    unfold transportReversed
    cases σ
    · rw [decide_eq_false_iff_not]; simp only [Bool.not_false] at k2; omega
    · rw [decide_eq_true_iff]; simp only [Bool.not_true] at k2; omega
  · rw [ite_eq_right hA]
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hA
    refine main false (D.any false) ?_
    obtain ⟨c,-,h2⟩ := (D.any false).values hP hS
    obtain ⟨c',-,h2'⟩ := (D.any true).values hP hS
    filter_upwards [h2, h2'] with n k1 k2
    unfold transportReversed
    rw [k1, k2]; simp

end CriticalFK.P2180
