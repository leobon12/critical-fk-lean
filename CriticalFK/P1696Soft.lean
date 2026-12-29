import CriticalFK.P560Plan
import CriticalFK.P1665Entries

/-! P1696: tools for `P560.Gap7`. All limits are taken along one ultrafilter, so a choice among finitely many possibilities is fixed from
some size on. Children of a node with macroscopic perimeter have bounded numbers, and there are boundedly many of them. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159

abbrev V : Ultrafilter ℕ := hyperfilter ℕ

theorem V_le : (V : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem along {q : ℕ → Prop} (h : ∀ᶠ j in atTop, q j) : ∀ᶠ j in (V : Filter ℕ), q j := V_le h

theorem pick {A : Type*} {s : Set A} (hs : s.Finite) {q : A → ℕ → Prop} (h : ∀ᶠ j in (V : Filter ℕ), ∃ a ∈ s, q a j) :
    ∃ a ∈ s, ∀ᶠ j in (V : Filter ℕ), q a j := by
  have h1 : (⋃ a ∈ s, {j | q a j}) ∈ V := by
    filter_upwards [h] with j ⟨a, ha, hj⟩ using mem_iUnion₂.2 ⟨a, ha, hj⟩
  exact (Ultrafilter.finite_biUnion_mem_iff hs).1 h1

theorem pick_le {N : ℕ} {q : ℕ → ℕ → Prop} (h : ∀ᶠ j in (V : Filter ℕ), ∃ i ≤ N, q i j) :
    ∃ i ≤ N, ∀ᶠ j in (V : Filter ℕ), q i j := pick (s := Iic N) (finite_Iic N) h

/-! Lists. -/

theorem countP_le {A : Type*} (L : List A) (q : A → Bool) {N : Finset ℝ≥0} (f : ℕ → ℝ≥0)
    (h1 : ∀ i e, L[i]? = some e → q e = true → f i ∈ N) (h2 : ∀ i i', i < L.length → i' < L.length → f i = f i' → i = i') :
    L.countP q ≤ N.card := by
  have e : L.countP q = (Finset.univ.filter fun i : Fin L.length => q L[i] = true).card := by
    conv_lhs => rw [← List.ofFn_getElem (xs := L), List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp
  rw [e]
  refine Finset.card_le_card_of_injOn (fun i => f i.val) (fun i hi => ?_) fun i _ i' _ h => Fin.ext (h2 _ _ i.isLt i'.isLt h)
  exact h1 i.val L[i] (List.getElem?_eq_getElem i.isLt) (Finset.mem_filter.1 hi).2

theorem rank_lt {A : Type*} (f : A → ℕ) (L : List A) {δ : ℝ} {N : ℕ} (hN : L.countP (fun x => decide (δ ≤ (f x : ℝ))) ≤ N)
    {y : A} (hy : y ∈ L) (hb : δ ≤ (f y : ℝ)) : ∃ r < N, (L.mergeSort (fun x y => decide (f x ≥ f y)))[r]? = some y := by
  set S := L.mergeSort (fun x y => decide (f x ≥ f y)) with hS
  have hp : S.Pairwise fun a b => decide (f a ≥ f b) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  obtain ⟨r, hr⟩ := List.getElem?_of_mem (List.mem_mergeSort.2 hy : y ∈ S)
  refine ⟨r, ?_, hr⟩
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hr
  rw [← (List.mergeSort_perm L (fun x y => decide (f x ≥ f y))).countP_eq, ← hS] at hN
  have h3 : (S.take (r + 1)).countP (fun x => decide (δ ≤ (f x : ℝ))) = (S.take (r + 1)).length := by
    refine List.countP_eq_length.2 fun a ha => ?_
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_take] at hi
    split_ifs at hi with h
    obtain ⟨h4, h5⟩ := List.getElem?_eq_some_iff.1 hi
    refine decide_eq_true (hb.trans ?_)
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | hlt
    · rw [← h2, ← h5]
    · have := List.pairwise_iff_getElem.1 hp i r h4 h1 hlt
      rw [h2, h5, decide_eq_true_eq] at this
      exact_mod_cast this
  have h4 := (List.take_sublist (r + 1) S).countP_le (p := fun x => decide (δ ≤ (f x : ℝ)))
  rw [h3, List.length_take] at h4
  change r < S.length at h1
  omega

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}

/-- **Few children are large.** -/
theorem count_bounded (g : P1374.Base (seqData P x t H) ()) {a : S12.Address} {v} (hv : t a = .inr v) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∀ c, finiteCaller (x j) a = some c →
      (callerTrace (x j).2.1 c).countP (fun e => decide (η * P j ≤ (e.child.filling.1 : ℝ))) ≤ N := by
  set N := (finite_big (path v) (P1374.top v) (show 0 < η / 2 by positivity)).toFinset with hN
  refine ⟨N.card, ?_⟩
  filter_upwards [P1374.base_ev g hv (show 0 < η / 2 by positivity), (show Tendsto P atTop atTop from g.scale).eventually_gt_atTop 0,
    g.ring a 1 one_pos] with j ⟨R, M⟩ hP hr c hc
  have ht : requestTrace (x j) a = callerTrace (x j).2.1 c := by simp [requestTrace, hc]
  have hall : ∀ i, ∃ τ, i < (callerTrace (x j).2.1 c).length → R i τ := fun i => by
    by_cases h : i < (callerTrace (x j).2.1 c).length
    · obtain ⟨τ, hτ⟩ := M.all i (by change i < (requestTrace (x j) a).length; rw [ht]; exact h)
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hall
  refine countP_le _ _ f (fun i e he hq => ?_) fun i i' hi hi' h => M.right (hf i hi) (h ▸ hf i' hi')
  have hi := (List.getElem?_eq_some_iff.1 he).1
  have he' : (requestTrace (x j) a)[i]? = some e := by rw [ht]; exact he
  have h1 := (child_size (List.mem_of_getElem? he) (show 0 ≤ 1 * P j by linarith) (hr e (List.mem_of_getElem? he'))).1
  have h2 := of_decide_eq_true hq
  have h3 := (abs_le.1 (M.size (hf i hi) he')).2
  have h4 : η ≤ (stepSize e.step : ℝ) / P j := (le_div_iff₀ hP).2 (h2.trans h1)
  rw [hN, Set.Finite.mem_toFinset]
  refine ⟨(M.dom (hf i hi)).2, ?_⟩
  change (stepSize e.step : ℝ) / P j - |G (path v) (f i)| ≤ η / 2 at h3
  linarith

/-- **Every large child has a bounded number**, also the last survivor. -/
theorem kids_bounded (g : P1374.Base (seqData P x t H) ()) {a : S12.Address} {v} (hv : t a = .inr v) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∀ᶠ j in atTop, ∀ c d, finiteCaller (x j) a = some c → d ∈ callerChildren (x j).2.1 c →
      η * P j ≤ d.disk.filling.1 → ∃ i ≤ B, finiteCaller (x j) (P873.child a i) = some d := by
  obtain ⟨N, h⟩ := count_bounded g hv hη
  refine ⟨N + 1, h.mono fun j hN c d hc hd hb => ?_⟩
  obtain ⟨i, hi, h1⟩ := rank_lt (fun d : FanCaller (ST1.representative (x j).2.1.1.1) => d.disk.filling.1)
    ((callerTrace (x j).2.1 c).map (detachedCaller (x j).2.1 c) ++ (terminalCaller (x j).2.1 c).toList) (N := N + 1 + 1) (by
      rw [List.countP_append, List.countP_map]
      have h2 : ((terminalCaller (x j).2.1 c).toList).length ≤ 1 := by cases terminalCaller (x j).2.1 c <;> simp
      refine Nat.add_le_add ((le_of_eq ?_).trans ((hN c hc).trans (Nat.le_succ N))) (List.countP_le_length.trans h2)
      refine List.countP_congr fun e _ => ?_
      simp only [Function.comp, P505.detachedCaller_disk]) (List.mem_mergeSort.1 hd) hb
  exact ⟨i, by omega, by rw [P873.finiteCaller_child, hc]; exact h1⟩

/-- The tree below a fixed address is the limit of the trees of the callers there. -/
theorem lim_sub (g : P1374.Base (seqData P x t H) ()) {l : S12.Address} {Y : ℕ → S12.PrimaryInput} {X : S12.PrimaryInput}
    (h : ∀ᶠ j in (V : Filter ℕ), ∃ d, finiteCaller (x j) l = some d ∧ Y j = callerTree (x j).2.1 d (P j) (pairAreaUnit (P j)))
    (hY : Tendsto Y V (𝓝 X)) : X = P1163.subtree l t := by
  have h1 : Tendsto (fun j => P1163.subtree l (finitePrimary (x j) (P j) (pairAreaUnit (P j)))) V (𝓝 (P1163.subtree l t)) :=
    ((P1163.continuous_subtree l).tendsto _).comp ((tendsto_pi_nhds.2 g.node).mono_left V_le)
  refine tendsto_nhds_unique hY (h1.congr' ?_)
  filter_upwards [h] with j ⟨d, hd, hj⟩
  rw [hj]; exact P1163.subtree_finitePrimary _ _ _ hd _ _

theorem sub_lim (g : P1374.Base (seqData P x t H) ()) (l : S12.Address) {d : ∀ j, FanCaller (ST1.representative (x j).2.1.1.1)}
    (h : ∀ᶠ j in (V : Filter ℕ), finiteCaller (x j) l = some (d j)) :
    Tendsto (fun j => callerTree (x j).2.1 (d j) (P j) (pairAreaUnit (P j))) V (𝓝 (P1163.subtree l t)) := by
  have h1 : Tendsto (fun j => P1163.subtree l (finitePrimary (x j) (P j) (pairAreaUnit (P j)))) V (𝓝 (P1163.subtree l t)) :=
    ((P1163.continuous_subtree l).tendsto _).comp ((tendsto_pi_nhds.2 g.node).mono_left V_le)
  refine h1.congr' (h.mono fun j hj => P1163.subtree_finitePrimary _ _ _ hj _ _)

end
end CriticalFK.P1696
