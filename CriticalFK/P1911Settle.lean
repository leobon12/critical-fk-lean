import CriticalFK.P1911Colour
import CriticalFK.P1911Weight
import CriticalFK.P1828Main

/-! P1911: **partners of the limit loops** in the finite maps, seen in a `Picture`: their perimeters, the marked one, and their colours (`settled`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop ParametrizedLoop loopOf)
open S08 S09 I01 P539
open P1828 (Map Loops Tours Chosen)

variable {ℓ : ST2.State × Loop → ℝ} {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- Loops of a simple disjoint collection are isolated. -/
theorem isolated {Γ : LoopCollection} (hD : Γ.IsSimpleDisjoint) (r : Occurrence Γ) : ∃ ρ > 0, ∀ k : Occurrence Γ, dist (occurrenceLoop k) (occurrenceLoop r) < ρ → k = r := by
  have d0 : 0 < (occurrenceLoop r).diameter := r.val.1.property
  have hG := ST3.finite_large_occurrences Γ ((occurrenceLoop r).diameter / 2) (half_pos d0)
  let G := hG.toFinset.erase r
  have hU : ∀ᶠ l in 𝓝 (occurrenceLoop r), (occurrenceLoop r).diameter / 2 < l.diameter ∧ ∀ k ∈ G, l ≠ occurrenceLoop k := by
    refine Filter.Eventually.and ?_ ((Finset.eventually_all _).2 fun k hk => ?_)
    · filter_upwards [Metric.ball_mem_nhds (occurrenceLoop r) (show 0 < (occurrenceLoop r).diameter / 4 by positivity)] with l hl
      linarith [(abs_lt.1 (P1828.diam_near _ _ hl)).1]
    · exact isOpen_ne.mem_nhds fun e => (Finset.ne_of_mem_erase hk) ((loop_inj hD).1 e).symm
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hU
  refine ⟨ρ, hρ, fun k hk => ?_⟩
  by_contra hn
  obtain ⟨h1, h2⟩ := h hk
  exact h2 k (Finset.mem_erase.2 ⟨hn, hG.mem_toFinset.2 h1⟩) rfl

/-- Perimeters of the partners. -/
def Perimeters (z : ℕ → PalmSample) (S : SphereMarked) (c : ∀ j, Occurrence S.1.1.2 → Loops (z j)) : Prop :=
  ∀ k : Occurrence S.1.1.2,
    Tendsto (fun j => (S03.bluePerimeter (Map (z j)) (c j k) : ℝ) / S03.B (ST4.size (z j).1)) atTop (𝓝 (intrinsicLength S.1.1.1 (occurrenceLoop k))) ∧
    Tendsto (fun j => (S03.redPerimeter (Map (z j)) (c j k) : ℝ) / S03.B (ST4.size (z j).1)) atTop (𝓝 (intrinsicLength S.1.1.1 (occurrenceLoop k)))

/-- **Partners exist.** -/
theorem partners (hP : Picture ℓ z S H) : ∃ η c, Chosen z S H η c ∧ Perimeters z S c := by
  have hD := hP.disjoint
  obtain ⟨η, hη, hm⟩ := hP.loops
  have : ∀ n, Nonempty (Loops (z n)) := fun n => ⟨(markedLoop (z n)).loop⟩
  have hM : P1828.Matched (I := fun j => Loops (z j)) (fun j L => loopOf (η j L)) (occurrenceLoop : Occurrence S.1.1.2 → Loop) :=
    fun ε hε => (hm ε hε).mono fun j ⟨A, B, e, h1, h2, h3⟩ => ⟨A, B, e, fun i => (h1 i).1, h2, h3⟩
  obtain ⟨c, hc, hl⟩ := P1828.picks hM (fun k => P1828.occurrence_pos k) (fun k l e => (loop_inj hD).1 e) (ST3.finite_large_occurrences S.1.1.2)
  have h : Chosen z S H η c := ⟨fun j L => hη j L, hc, hl, hD.1, hP.plane, hD.2⟩
  refine ⟨η, c, h, fun k => ?_⟩
  have key : ∀ ε > 0, ∀ᶠ j in atTop,
      |(S03.bluePerimeter (Map (z j)) (c j k) : ℝ) / S03.B (ST4.size (z j).1) - intrinsicLength S.1.1.1 (occurrenceLoop k)| < ε ∧
      |(S03.redPerimeter (Map (z j)) (c j k) : ℝ) / S03.B (ST4.size (z j).1) - intrinsicLength S.1.1.1 (occurrenceLoop k)| < ε := by
    intro ε hε
    obtain ⟨ρ, hρ, hiso⟩ := isolated hD k
    have d0 := P1828.occurrence_pos k
    set τ := min ε (min (ρ / 2) ((occurrenceLoop k).diameter / 4)) with hτ
    have τ0 : 0 < τ := lt_min hε (lt_min (half_pos hρ) (by positivity))
    have τ1 : τ ≤ ε := min_le_left _ _
    have τ2 : τ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have τ3 : τ ≤ (occurrenceLoop k).diameter / 4 := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hm τ τ0, (hc k).eventually (Metric.ball_mem_nhds _ τ0)] with j ⟨A, B, e, h1, h2, _⟩ h4
    have h4 : dist (loopOf (η j (c j k))) (occurrenceLoop k) < τ := h4
    have hA : c j k ∈ A := by
      by_contra hn
      have h5 := h2 _ hn
      have h6 := (abs_lt.1 (P1828.diam_near _ _ h4)).1
      linarith
    obtain ⟨h5, h6, h7⟩ := h1 ⟨c j k, hA⟩
    have h5 : dist (loopOf (η j (c j k))) (occurrenceLoop (e ⟨c j k, hA⟩).val) < τ := h5
    have h8 : (e ⟨c j k, hA⟩).val = k := hiso _ (by
      have := dist_triangle_left (occurrenceLoop (e ⟨c j k, hA⟩).val) (occurrenceLoop k) (loopOf (η j (c j k)))
      linarith)
    rw [h8] at h6 h7
    exact ⟨h6.trans_le τ1, h7.trans_le τ1⟩
  constructor
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun j hj => by rw [Real.dist_eq]; exact hj.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun j hj => by rw [Real.dist_eq]; exact hj.2

variable {η : ∀ j, Loops (z j) → ParametrizedLoop} {c : ∀ j, Occurrence S.1.1.2 → Loops (z j)}

/-- The marked loop is the partner of the marked loop. -/
theorem marked_partner (hP : Picture ℓ z S H) (h : Chosen z S H η c) {i : Occurrence S.1.1.2} (hi : occurrenceLoop i = S.2.1) :
    ∀ᶠ j in atTop, (markedLoop (z j)).loop = c j i := by
  obtain ⟨ζ, hζ, hl', -⟩ := hP.central
  rw [← hi] at hl'
  have hfin := ST3.finite_large_occurrences S.1.1.2
  have e (j) : loopOf (η j (markedLoop (z j)).loop) = loopOf (ζ j) :=
    P192.loopOf_eq_of_range (h.tour j _).1 (hζ j).1 ((h.tour j _).2.trans (hζ j).2.symm)
  have d0 := P1828.occurrence_pos i
  have hG' := hfin ((occurrenceLoop i).diameter / 2 / 2) (by positivity)
  have h1 : ∀ᶠ j in atTop, ∀ k ∈ hG'.toFinset, k ≠ i → loopOf (ζ j) ≠ loopOf (η j (c j k)) :=
    (Finset.eventually_all _).2 fun k _ => by
      by_cases hki : k = i
      · exact Eventually.of_forall fun _ h1 => (h1 hki).elim
      · exact (hl'.prodMk_nhds (h.conv k)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
          (show (occurrenceLoop i, occurrenceLoop k) ∈ (diagonal Loop)ᶜ from h.inj (Ne.symm hki))) |>.mono fun j h1 _ => h1
  filter_upwards [h1, h.large _ (half_pos d0), hl'.eventually (Metric.ball_mem_nhds _ (show 0 < (occurrenceLoop i).diameter / 4 by positivity))]
    with j h1 h2 h3
  have h4 := (abs_lt.1 (P1828.diam_near _ _ h3)).1
  obtain ⟨k, hk, h5⟩ := h2 (markedLoop (z j)).loop (by rw [e]; linarith)
  by_cases hki : k = i
  · rw [h5, hki]
  · exact (h1 k (hG'.mem_toFinset.2 hk) hki (by rw [← e, h5])).elim

/-- `Out` read on the bounded side. -/
theorem out_false {l i : Loop} (hd : Disjoint i.trace l.trace) {P : ST3.Sphere} (hP : P ∈ i.trace) : P ∈ sideDomain l false ↔ ¬ Out l i := by
  rw [out_iff hd hP, interior_eq]
  unfold ST3.loopInterior
  rw [mem_compl_iff, mem_union, not_or]
  exact and_iff_right (disjoint_left.1 hd hP)

/-- **The number of finite loops between two partners** is the number of the limit loops between the two loops. -/
theorem count_sep (hD : S.1.1.2.IsSimpleDisjoint) (h : Chosen z S H η c) {i m : Occurrence S.1.1.2} {p q : ∀ j, Source (markOf (z j)).1} {P Q : ST3.Sphere}
    (hP : P ∈ (occurrenceLoop i).trace) (hQ : Q ∈ (occurrenceLoop m).trace)
    (p1 : ∀ j, p j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j i))
    (q1 : ∀ j, q j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j m))
    (hp : Tendsto (fun j => H j (p j)) atTop (𝓝 P)) (hq : Tendsto (fun j => H j (q j)) atTop (𝓝 Q)) :
    ∀ᶠ j in atTop, (P1828.between (Map (z j)) (c j i) (c j m) (p j) (q j)).card = (sep i m).ncard := by
  have hfin := ST3.finite_large_occurrences S.1.1.2
  have hi := P1828.occurrence_pos i
  have hm := P1828.occurrence_pos m
  set r := min (occurrenceLoop i).diameter (occurrenceLoop m).diameter / 4 with hr
  have r0 : 0 < r := by have := lt_min hi hm; positivity
  obtain ⟨ε, hε, hsm⟩ := P1828.small_separate r0
  let T := (sep_finite hD i m).toFinset
  let F := (hfin (ε / 2) (half_pos hε)).toFinset ∪ T
  have mT : ∀ k, k ∈ T ↔ k ≠ i ∧ k ≠ m ∧ ¬ (P ∈ sideDomain (occurrenceLoop k) false ↔ Q ∈ sideDomain (occurrenceLoop k) false) := fun k => by
    rw [Finite.mem_toFinset]
    change (occurrenceLoop k ≠ occurrenceLoop i ∧ occurrenceLoop k ≠ occurrenceLoop m ∧ _) ↔ _
    rw [ne_eq, ne_eq, loop_inj hD, loop_inj hD]
    refine and_congr_right fun k1 => and_congr_right fun k2 => ?_
    rw [out_false (hD.2 i k (Ne.symm k1)) hP, out_false (hD.2 m k (Ne.symm k2)) hQ, not_iff_not]
    exact not_iff_not.symm
  have big {k : Occurrence S.1.1.2} (hk : 4 * r ≤ (occurrenceLoop k).diameter) : ∀ᶠ j in atTop, 2 * r < (loopOf (η j (c j k))).diameter := by
    have h1 := (h.conv k).eventually (Metric.ball_mem_nhds _ (half_pos r0))
    filter_upwards [h1] with j hj
    linarith [(abs_lt.1 (P1828.diam_near _ _ hj)).1]
  have e1 : ∀ᶠ j in atTop, ∀ k ∈ F, ∀ l ∈ insert i (insert m F), k ≠ l → c j k ≠ c j l :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => (h hkl).elim
      · exact (h.ne hkl).mono fun _ h _ => h
  have e2 : ∀ᶠ j in atTop, ∀ k ∈ F, k ≠ i → k ≠ m → ((p j ∈ S03.blueSide (Map (z j)) (c j k) ↔ q j ∈ S03.blueSide (Map (z j)) (c j k)) ↔
      (P ∈ sideDomain (occurrenceLoop k) false ↔ Q ∈ sideDomain (occurrenceLoop k) false)) :=
    (Finset.eventually_all _).2 fun k _ => by
      by_cases hk : k ≠ i ∧ k ≠ m
      · exact (h.separates k hp hq (disjoint_left.1 (h.apart i k hk.1.symm) hP)
          (disjoint_left.1 (h.apart m k hk.2.symm) hQ)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ h1 h2 => (hk ⟨h1, h2⟩).elim
  filter_upwards [e1, e2, h.large ε hε, big (k := i) (by rw [hr]; linarith [min_le_left (occurrenceLoop i).diameter (occurrenceLoop m).diameter]),
    big (k := m) (by rw [hr]; linarith [min_le_right (occurrenceLoop i).diameter (occurrenceLoop m).diameter])] with j h1 h2 h3 h4 h5
  have e : P1828.between (Map (z j)) (c j i) (c j m) (p j) (q j) = T.image (c j) := by
    ext L
    simp only [P1828.between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨l1, l2, l3⟩
      have hL : ε < (loopOf (η j L)).diameter := by
        by_contra hc
        obtain ⟨x, hx⟩ := (h.tour j L).component
        have := hsm _ (not_lt.1 hc) _ _ (P170.trace_connected (loopOf (η j (c j i)))) (P170.trace_connected (loopOf (η j (c j m))))
          ((h.tour j _).disjoint (h.tour j L) l1.symm) ((h.tour j _).disjoint (h.tour j L) l2.symm) h4 h5 x
          (H j (p j)) ((h.tour j _).trace ▸ mem_image_of_mem _ (p1 j)) (H j (q j)) ((h.tour j _).trace ▸ mem_image_of_mem _ (q1 j))
        rw [← hx] at this
        exact l3 ((P1828.moved (H j) L (p j)).symm.trans (this.trans (P1828.moved (H j) L (q j))))
      obtain ⟨k, hk, rfl⟩ := h3 L hL
      have hkF : k ∈ F := Finset.mem_union_left _ ((hfin _ (half_pos hε)).mem_toFinset.2 hk)
      have k1 : k ≠ i := fun e => l1 (by rw [e])
      have k2 : k ≠ m := fun e => l2 (by rw [e])
      exact ⟨k, (mT k).2 ⟨k1, k2, fun h' => l3 ((h2 k hkF k1 k2).2 h')⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hkF : k ∈ F := Finset.mem_union_right _ hk
      obtain ⟨k1, k2, k3⟩ := (mT k).1 hk
      exact ⟨h1 k hkF i (by simp) k1, h1 k hkF m (by simp) k2, fun h' => k3 ((h2 k hkF k1 k2).1 h')⟩
  rw [e, Finset.card_image_of_injOn, Set.ncard_eq_toFinset_card _ (sep_finite hD i m)]
  intro k hk l hl hkl
  by_contra hne
  exact h1 k (Finset.mem_union_right _ hk) l (by simp [F, Finset.mem_coe.1 hl]) hne hkl

/-- **The colours of the partners**: the blue side goes to the bounded side for exactly the loops of the colour of the marked loop. -/
theorem settled (hP : Picture ℓ z S H) (h : Chosen z S H η c) {i : Occurrence S.1.1.2} (hi : occurrenceLoop i = S.2.1) (m : Occurrence S.1.1.2) :
    ∃ b : Bool, (b = false ↔ Same S.1.1.2 (occurrenceLoop i) (occurrenceLoop m)) ∧
      ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j m) = sideDomain (loopOf (η j (c j m))) b := by
  have hD := hP.disjoint
  have hb : ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i) = sideDomain (loopOf (η j (c j i))) false := by
    have hc := marked_partner hP h hi
    obtain ⟨ζ, hζ, -, h3⟩ := hP.central
    filter_upwards [hc, h3] with j h4 h5
    have e : loopOf (η j (markedLoop (z j)).loop) = loopOf (ζ j) :=
      P192.loopOf_eq_of_range (h.tour j _).1 (hζ j).1 ((h.tour j _).2.trans (hζ j).2.symm)
    rw [← e] at h5
    exact (congrArg (fun K => H j '' S03.blueSide (Map (z j)) K) h4.symm).trans (h5.trans (congrArg (fun K => sideDomain (loopOf (η j K)) false) h4))
  by_cases hmi : i = m
  · subst hmi
    exact ⟨false, ⟨fun _ => same_refl hD i, fun _ => rfl⟩, hb⟩
  obtain ⟨P, p, hP', p1, p2⟩ := h.trace_seq i
  obtain ⟨Q, q, hQ, q1, q2⟩ := h.trace_seq m
  have hN := count_sep hD h hP' hQ p1 q1 p2 q2
  obtain ⟨s, hs⟩ := side_exists (h.simple m) (h.plane m) (disjoint_left.1 (h.apart i m hmi) hP')
  obtain ⟨t, ht⟩ := side_exists (h.simple i) (h.plane i) (disjoint_left.1 (h.apart m i (Ne.symm hmi)) hQ)
  have o1 : Out (occurrenceLoop i) (occurrenceLoop m) ↔ t = true :=
    (out_iff (h.apart m i (Ne.symm hmi)) hQ).trans (side_unique (c := true) (h.simple i) (h.plane i) ht)
  have o2 : Out (occurrenceLoop m) (occurrenceLoop i) ↔ s = true :=
    (out_iff (h.apart i m hmi) hP').trans (side_unique (c := true) (h.simple m) (h.plane m) hs)
  have hsame := same_parity hD i m
  rw [o1, o2] at hsame
  refine ⟨if Same S.1.1.2 (occurrenceLoop i) (occurrenceLoop m) then false else true, by
    by_cases hS : Same S.1.1.2 (occurrenceLoop i) (occurrenceLoop m)
    · exact ⟨fun _ => hS, fun _ => ite_eq_left hS⟩
    · exact ⟨fun e => absurd e (by rw [ite_eq_right hS]; decide), fun h => absurd h hS⟩, ?_⟩
  filter_upwards [hN, hb, h.finite_plane i, h.point i q2 ht, h.ne hmi, h.sides m, h.finite_plane m, h.point m p2 hs] with j h1 h2 h3 h4 h5 ⟨b', h8⟩ h9 h10
  have h6 := P1828.pair_parity (P84.side_facts P70.U3_tutte_of (z j).2.1.1.1) (P1828.sides_exist (z j).2.1.1.1) h5 (p1 j) (q1 j)
  have a : q j ∈ S03.blueSide (Map (z j)) (c j i) ↔ t = false := (P1828.moved (H j) (c j i) (q j)).symm.trans ((iff_of_eq (congrArg (H j (q j) ∈ ·) h2)).trans
    (side_unique (c := false) ⟨_, rfl, (h.tour j _).1⟩ h3 h4))
  have a' : p j ∈ S03.blueSide (Map (z j)) (c j m) ↔ s = b' := (P1828.moved (H j) (c j m) (p j)).symm.trans ((iff_of_eq (congrArg (H j (p j) ∈ ·) h8)).trans
    (side_unique (c := b') ⟨_, rfl, (h.tour j _).1⟩ h9 h10))
  have h7 : Even (sep i m).ncard ↔ (t = false ↔ s = b') :=
    (iff_of_eq (congrArg Even h1)).symm.trans (h6.trans (iff_congr a a'))
  rw [h8]
  congr 1
  rw [h7] at hsame
  by_cases hS : Same S.1.1.2 (occurrenceLoop i) (occurrenceLoop m)
  · rw [ite_eq_left hS]
    have := hsame.1 hS
    revert this; cases s <;> cases t <;> cases b' <;> simp
  · rw [ite_eq_right hS]
    have := mt hsame.2 hS
    revert this; cases s <;> cases t <;> cases b' <;> simp

end CriticalFK.P1911
