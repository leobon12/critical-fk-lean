import CriticalFK.P1879Stop
import CriticalFK.P1291Block

/-! P1879: what is needed of the entries (`Tidy`): windows of a macroscopic size, many labels, bounded perimeter. It holds for the
callers at finitely many addresses and for callers stopped before the end of the route. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1879
open I01 S48 P1160 P1691 P560 P1697
open P1291 (stopped)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Callers of the finite maps at one sample. -/
abbrev Coll (p : PrimaryData Ω) (ω : Ω) := ∀ j, FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop

structure Tidy (p : PrimaryData Ω) (ω : Ω) (E : Coll p ω) : Prop where
  wide : ∀ m, ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, E j d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary →
    Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t
  many : ∀ K, ∃ N : ℕ, ∀ᶠ j in atTop, ∀ d, E j d →
    K ≤ ((Finset.range N).filter fun m => ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary).card
  size : ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, E j d → (d.disk.filling.1 : ℝ) ≤ n * p.scale j

theorem Tidy.sub {E E' : Coll p ω} (h : Tidy p ω E) (hs : ∀ᶠ j in atTop, ∀ d, E' j d → E j d) : Tidy p ω E' where
  wide m := by obtain ⟨n, hn⟩ := h.wide m; exact ⟨n, by filter_upwards [hn, hs] with j h1 h2 d hd using h1 d (h2 d hd)⟩
  many K := by obtain ⟨n, hn⟩ := h.many K; exact ⟨n, by filter_upwards [hn, hs] with j h1 h2 d hd using h1 d (h2 d hd)⟩
  size := by obtain ⟨n, hn⟩ := h.size; exact ⟨n, by filter_upwards [hn, hs] with j h1 h2 d hd using h1 d (h2 d hd)⟩

theorem Tidy.empty : Tidy p ω fun _ _ => False :=
  ⟨fun _ => ⟨0, .of_forall fun _ _ h => h.elim⟩, fun _ => ⟨0, .of_forall fun _ _ h => h.elim⟩, ⟨0, .of_forall fun _ _ h => h.elim⟩⟩

/-- A common number for finitely many eventual statements. -/
theorem common {ι : Type*} [Finite ι] {Q : ι → ℕ → ℕ → Prop} (mono : ∀ r n n' j, 0 < p.scale j → n ≤ n' → Q r n j → Q r n' j)
    (hP : Tendsto p.scale atTop atTop) (h : ∀ r, ∃ n, ∀ᶠ j in atTop, Q r n j) : ∃ n, ∀ᶠ j in atTop, ∀ r, Q r n j := by
  choose n hn using h
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, ?_⟩
  filter_upwards [eventually_all.2 hn, hP.eventually_gt_atTop 0] with j hj h0 r
  exact mono r _ _ j h0 (hN ⟨r, rfl⟩) (hj r)

theorem many_mono {q : ℕ → Prop} [DecidablePred q] {n n' : ℕ} (h : n ≤ n') : ((Finset.range n).filter q).card ≤ ((Finset.range n').filter q).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem Tidy.union {ι : Type*} [Finite ι] (hP : Tendsto p.scale atTop atTop) {E : ι → Coll p ω} (h : ∀ r, Tidy p ω (E r)) :
    Tidy p ω fun j d => ∃ r, E r j d where
  wide m := by
    obtain ⟨n, hn⟩ := common (Q := fun r n j => ∀ d, E r j d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary →
      Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t)
      (fun r n n' j h0 h1 h2 d hd t ht hb => (h2 d hd t ht hb).mono (scale_le h0.le h1)) hP fun r => (h r).wide m
    exact ⟨n, hn.mono fun j hj d ⟨r, hd⟩ => hj r d hd⟩
  many K := by
    obtain ⟨n, hn⟩ := common (Q := fun r n j => ∀ d, E r j d →
      K ≤ ((Finset.range n).filter fun m => ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary).card)
      (fun r n n' j h0 h1 h2 d hd => (h2 d hd).trans (many_mono h1)) hP fun r => (h r).many K
    exact ⟨n, hn.mono fun j hj d ⟨r, hd⟩ => hj r d hd⟩
  size := by
    obtain ⟨n, hn⟩ := common (Q := fun r n j => ∀ d, E r j d → (d.disk.filling.1 : ℝ) ≤ n * p.scale j)
      (fun r n n' j h0 h1 h2 d hd => (h2 d hd).trans (by gcongr)) hP fun r => (h r).size
    exact ⟨n, hn.mono fun j hj d ⟨r, hd⟩ => hj r d hd⟩

theorem Tidy.or (hP : Tendsto p.scale atTop atTop) {E E' : Coll p ω} (h : Tidy p ω E) (h' : Tidy p ω E') : Tidy p ω fun j d => E j d ∨ E' j d := by
  refine (Tidy.union (E := fun r : Bool => cond r E E') hP fun r => by cases r <;> assumption).sub (.of_forall fun j d hd => ?_)
  rcases hd with hd | hd
  exacts [⟨true, hd⟩, ⟨false, hd⟩]

/-- What is assumed of the sample. -/
structure Calm (p : PrimaryData Ω) (ω : Ω) : Prop where
  typ : Typ p ω
  neat : ∀ s, Neat (lim p ω s)
  up : P1291.Upright p ω
  good : P1311.Good p ω

theorem Fam.tidy (H : Calm p ω) {s : Bool} {b : List ℕ} {E : Coll p ω} (F : Fam p ω s b E)
    (hs : ∃ C, ∀ᶠ j in atTop, ∀ d, E j d → (d.disk.filling.1 : ℝ) ≤ C * p.scale j) : Tidy p ω E := by
  refine ⟨F.wide H.typ, F.many H.typ (H.neat s), ?_⟩
  obtain ⟨C, hC⟩ := hs
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨n, ?_⟩
  filter_upwards [hC, H.typ.base.scale.eventually_gt_atTop 0] with j h1 h2 d hd
  exact (h1 d hd).trans (mul_le_mul_of_nonneg_right hn h2.le)

/-- Each address has a birth. -/
theorem exists_born (H : Calm p ω) (s : Bool) (a : List ℕ) : ∃ b, Born (lim p ω s) b a := by
  have self : ∀ b, ¬ Goes (lim p ω s) b → Born (lim p ω s) b b := fun b hb =>
    ⟨List.prefix_refl _, hb, fun b' h1 h2 h3 => absurd (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)) h3⟩
  induction a using List.reverseRecOn with
  | nil =>
    refine ⟨[], self _ fun hg => ?_⟩
    obtain ⟨j, h1, c, h2, -⟩ := ((fresh_ev H.typ s []).and (H.typ.conv.caller (sideAddress s []))).exists
    have h3 := (h1 c h2).2 hg
    have h4 : c.fresh = true := by
      obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.1 h2
      cases s <;> · have h := Option.some.inj h
                    rw [← h]; rfl
    rw [h3] at h4; cases h4
  | append_singleton a k ih =>
    by_cases hg : Goes (lim p ω s) (a ++ [k])
    · obtain ⟨b, hb⟩ := ih; exact ⟨b, born_child hb hg⟩
    · exact ⟨_, self _ hg⟩

/-- **Callers at one address.** -/
theorem node_tidy (H : Calm p ω) (A : S12.Address) : Tidy p ω fun j d => d.fresh = false ∧ finiteCaller (p.finite j ω) A = some d := by
  obtain ⟨s, a, rfl⟩ := exists_side A
  obtain ⟨b, hb⟩ := exists_born H s a
  by_cases hab : a = b
  · subst hab
    refine Tidy.empty.sub ?_
    filter_upwards [fresh_ev H.typ s a] with j hj d ⟨h1, h2⟩
    exact hb.root ((hj d h2).1 h1)
  · obtain ⟨C, -, hC⟩ := per_high H.typ (sideAddress s a)
    exact ((fam_node H.typ (H.neat s) hb hab).tidy H ⟨C, hC⟩).sub (.of_forall fun _ _ hd => hd.2)

theorem nodes_tidy (H : Calm p ω) (F : Finset S12.Address) :
    Tidy p ω fun j d => d.fresh = false ∧ ∃ A ∈ F, finiteCaller (p.finite j ω) A = some d :=
  (Tidy.union (ι := F) H.typ.base.scale fun A => node_tidy H A.1).sub (.of_forall fun j d ⟨h1, A, h2, h3⟩ => ⟨⟨A, h2⟩, h1, h3⟩)

end CriticalFK.P1879
