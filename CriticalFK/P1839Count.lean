import CriticalFK.P1839Even

/-! P1839: the number of the loops which separate two loops of the label is, from some stage on, the number for the maps (`count`),
and the formula `Outside` in terms of this number (`outside_main`, `outside_iff`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1839
open I01 P704 P1830 ST3 S09 P539
open P1828 (Chosen Loops Map even between moved diam_near small_separate)

/-- The loops of the label which separate the points P and Q. -/
def Splits (v : Label) (i m k : Occurrence v.1.1.2) (P Q : ST3.Sphere) : Prop := k ≠ i ∧ k ≠ m ∧
  ¬ (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)

variable {b : ℕ → Bare} {v : Label} {c : ∀ j, Occurrence v.1.1.2 → Loops (pal (b j))}

/-- As `P1828.Chosen.count`, with the number itself. -/
theorem count (hc : Chosen (fun j => pal (b j)) (asSphere v) (fun j => chart (b j)) (fun j => tour (b j)) c)
    {i m : Occurrence v.1.1.2} {p q : ∀ j, Source (markOf (pal (b j))).1} {P Q : ST3.Sphere}
    (hP : P ∈ (occurrenceLoop i).trace) (hQ : Q ∈ (occurrenceLoop m).trace)
    (p1 : ∀ j, p j ∈ ST1.interfaceTrace (Map (pal (b j))).1.val (Map (pal (b j))).2 (c j i))
    (q1 : ∀ j, q j ∈ ST1.interfaceTrace (Map (pal (b j))).1.val (Map (pal (b j))).2 (c j m))
    (hp : Tendsto (fun j => chart (b j) (p j)) atTop (𝓝 P)) (hq : Tendsto (fun j => chart (b j) (q j)) atTop (𝓝 Q)) :
    ∃ T : Finset (Occurrence v.1.1.2), (∀ k, k ∈ T ↔ Splits v i m k P Q) ∧
      ∀ᶠ j in atTop, (between (Map (pal (b j))) (c j i) (c j m) (p j) (q j)).card = T.card := by
  have hfin := finite_large_occurrences v.1.1.2
  have hi : 0 < (occurrenceLoop i).diameter := i.val.1.property
  have hm : 0 < (occurrenceLoop m).diameter := m.val.1.property
  set r := min (occurrenceLoop i).diameter (occurrenceLoop m).diameter / 4 with hr
  have r0 : 0 < r := by have := lt_min hi hm; positivity
  have ri : 4 * r ≤ (occurrenceLoop i).diameter := by rw [hr]; linarith [min_le_left (occurrenceLoop i).diameter (occurrenceLoop m).diameter]
  have rm : 4 * r ≤ (occurrenceLoop m).diameter := by rw [hr]; linarith [min_le_right (occurrenceLoop i).diameter (occurrenceLoop m).diameter]
  obtain ⟨ε, hε, hsm⟩ := small_separate r0
  let F := (hfin (ε / 2) (half_pos hε)).toFinset
  let T := F.filter fun k => Splits v i m k P Q
  have hT (k) : k ∈ T ↔ k ∈ F ∧ Splits v i m k P Q := Finset.mem_filter
  have small (k) (hk : Splits v i m k P Q) : k ∈ F := by
    refine (hfin _ (half_pos hε)).mem_toFinset.2 ?_
    by_contra hn
    obtain ⟨x, hx⟩ := (P495.sideDomains_twoSides (hc.simple k) (hc.plane k)).connA.nonempty
    have hx' := (P495.sideDomains_twoSides (hc.simple k) (hc.plane k)).compA hx
    have := hsm (occurrenceLoop k) (by have : ¬ ε / 2 < _ := hn; linarith) _ _ (P170.trace_connected (occurrenceLoop i))
      (P170.trace_connected (occurrenceLoop m)) (hc.apart i k hk.1.symm) (hc.apart m k hk.2.1.symm)
      (show 2 * r < (occurrenceLoop i).diameter by linarith) (show 2 * r < (occurrenceLoop m).diameter by linarith) x P hP Q hQ
    exact hk.2.2 ((congrArg (fun A => (P ∈ A ↔ Q ∈ A)) hx').mp this)
  have big {k : Occurrence v.1.1.2} (hk : 4 * r ≤ (occurrenceLoop k).diameter) : ∀ᶠ j in atTop, 2 * r < (loopOf (tour (b j) (c j k))).diameter := by
    have h1 := (hc.conv k).eventually (Metric.ball_mem_nhds _ (half_pos r0))
    filter_upwards [h1] with j hj
    have := (abs_lt.1 (diam_near _ _ hj)).1
    change _ < _ - (occurrenceLoop k).diameter at this
    linarith
  have e1 : ∀ᶠ j in atTop, ∀ k ∈ F, ∀ l ∈ insert i (insert m F), k ≠ l → c j k ≠ c j l :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => (h hkl).elim
      · exact (hc.ne hkl).mono fun _ h _ => h
  have e2 : ∀ᶠ j in atTop, ∀ k ∈ F, k ≠ i → k ≠ m → ((p j ∈ S03.blueSide (Map (pal (b j))) (c j k) ↔
      q j ∈ S03.blueSide (Map (pal (b j))) (c j k)) ↔
      (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)) :=
    (Finset.eventually_all _).2 fun k _ => by
      by_cases hk : k ≠ i ∧ k ≠ m
      · exact (hc.separates k hp hq (disjoint_left.1 (hc.apart i k hk.1.symm) hP)
          (disjoint_left.1 (hc.apart m k hk.2.symm) hQ)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ h1 h2 => (hk ⟨h1, h2⟩).elim
  refine ⟨T, fun k => ⟨fun hk => ((hT k).1 hk).2, fun hk => (hT k).2 ⟨small k hk, hk⟩⟩, ?_⟩
  filter_upwards [e1, e2, hc.large ε hε, big ri, big rm] with j h1 h2 h3 h4 h5
  have e : between (Map (pal (b j))) (c j i) (c j m) (p j) (q j) = T.image (c j) := by
    ext L
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hT]
    unfold Splits
    constructor
    · rintro ⟨l1, l2, l3⟩
      have hL : ε < (loopOf (tour (b j) L)).diameter := by
        by_contra hn
        obtain ⟨x, hx⟩ := (hc.tour j L).component
        have := hsm _ (not_lt.1 hn) _ _ (P170.trace_connected (loopOf (tour (b j) (c j i))))
          (P170.trace_connected (loopOf (tour (b j) (c j m))))
          ((hc.tour j _).disjoint (hc.tour j L) l1.symm) ((hc.tour j _).disjoint (hc.tour j L) l2.symm) h4 h5 x
          (chart (b j) (p j)) ((hc.tour j _).trace ▸ mem_image_of_mem _ (p1 j)) (chart (b j) (q j))
            ((hc.tour j _).trace ▸ mem_image_of_mem _ (q1 j))
        rw [← hx] at this
        exact l3 ((moved (chart (b j)) L (p j)).symm.trans (this.trans (moved (chart (b j)) L (q j))))
      obtain ⟨k, hk, rfl⟩ := h3 L hL
      have hkF : k ∈ F := (hfin _ (half_pos hε)).mem_toFinset.2 hk
      have k1 : k ≠ i := fun e => l1 (by rw [e])
      have k2 : k ≠ m := fun e => l2 (by rw [e])
      exact ⟨k, ⟨hkF, k1, k2, fun h' => l3 ((h2 k hkF k1 k2).2 h')⟩, rfl⟩
    · rintro ⟨k, ⟨hkF, k1, k2, k3⟩, rfl⟩
      exact ⟨h1 k hkF i (by simp) k1, h1 k hkF m (by simp) k2, fun h' => k3 ((h2 k hkF k1 k2).1 h')⟩
  rw [e, Finset.card_image_of_injOn]
  intro k hk l hl hkl
  by_contra hne
  exact h1 k ((hT k).1 hk).1 l (by simp [((hT l).1 hl).1]) hne hkl

/-! The formula. -/
section Formula
theorem in_iff {K L : Loop} (hd : Disjoint L.trace K.trace) {P : ST3.Sphere} (hP : P ∈ L.trace) :
    In K L ↔ P ∈ S08.sideDomain K false :=
  ⟨fun h => h hP, fun h => P170.subset_inner (P170.trace_connected L) hd ⟨P, hP, h⟩⟩

theorem present_index (k : Occurrence v.1.1.2) : present v (P493.occurrenceIndex k) := by
  unfold present; rw [P493.occurrenceIndex_spec]; exact Option.some_ne_none _

theorem no_at (k : Occurrence v.1.1.2) : loopNo v (P493.occurrenceIndex k) = occurrenceLoop k := P493.enumLoop_occurrenceIndex k

theorem no_present {n : ℕ} (h : present v n) : ∃ k : Occurrence v.1.1.2, P493.occurrenceIndex k = n ∧ loopNo v n = occurrenceLoop k :=
  ⟨P493.slotOccurrence _ n h, P493.index_slotOccurrence _ n h, P493.enumLoop_slotOccurrence _ n h⟩

variable (hv : Fine v)

variable {m : Occurrence v.1.1.2} {s : Bool}
  (top : ∀ k : Occurrence v.1.1.2, k ≠ m → even (sideOf v (occurrenceLoop k) false) < even (sideOf v (occurrenceLoop m) false))
  (hs : sideOf v (occurrenceLoop m) s = v.2)
include top

theorem main_iff (n : ℕ) : Main v n ↔ present v n ∧ loopNo v n = occurrenceLoop m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨k, -, hk⟩ := no_present h1
    by_contra hn
    have hkm : k ≠ m := fun e => hn (by rw [hk, e])
    have h3 := h2 _ (present_index m) (by rw [no_at]; exact Ne.symm hn)
    rw [no_at, hk] at h3
    exact lt_asymm h3 (top k hkm)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk hne => ?_⟩
    obtain ⟨l, -, hl⟩ := no_present hk
    rw [h2, hl] at hne ⊢
    exact top l fun e => hne (by rw [e])

include hv hs

theorem outside_eq (l : Loop) : Outside v l ↔ (l = occurrenceLoop m ∧ s = true) ∨ (l ≠ occurrenceLoop m ∧
    (EvenCut v l (P493.occurrenceIndex m) ↔ ((In (occurrenceLoop m) l ↔ s = false) ↔ ¬ In l (occurrenceLoop m)))) := by
  have one (t : Bool) (ht : sideOf v (occurrenceLoop m) t = v.2) : t = s := by
    by_contra hn
    have := side_ne hv m
    cases t <;> cases s <;> simp_all
  have cut (n) (hn : loopNo v n = occurrenceLoop m) : EvenCut v l n = EvenCut v l (P493.occurrenceIndex m) := by
    unfold EvenCut Cut; rw [hn, no_at]
  constructor
  · rintro ⟨n, t, h1, h2, h3⟩
    obtain ⟨-, h4⟩ := (main_iff top n).1 h1
    rw [h4] at h2 h3
    rw [cut n h4, one t h2] at h3
    exact h3
  · intro h
    refine ⟨P493.occurrenceIndex m, s, (main_iff top _).2 ⟨present_index m, no_at m⟩, ?_, ?_⟩
    · rw [no_at]; exact hs
    · rw [no_at]; exact h

theorem outside_main : Outside v (occurrenceLoop m) ↔ s = true := by
  rw [outside_eq hv top hs]; simp

theorem outside_iff {i : Occurrence v.1.1.2} (hi : i ≠ m) {P Q : ST3.Sphere} (hP : P ∈ (occurrenceLoop m).trace)
    (hQ : Q ∈ (occurrenceLoop i).trace) {T : Finset (Occurrence v.1.1.2)} (hT : ∀ k, k ∈ T ↔ Splits v m i k P Q) :
    Outside v (occurrenceLoop i) ↔ (Even T.card ↔ ((Q ∈ S08.sideDomain (occurrenceLoop m) false ↔ s = false) ↔
      ¬ P ∈ S08.sideDomain (occurrenceLoop i) false)) := by
  have hne : occurrenceLoop i ≠ occurrenceLoop m := fun e => hi (loop_inj hv e)
  have hd := hv.good.disjoint.2
  have key : EvenCut v (occurrenceLoop i) (P493.occurrenceIndex m) ↔ Even T.card := by
    have h1 (n) : n ∈ T.image P493.occurrenceIndex ↔ Cut v (occurrenceLoop i) (P493.occurrenceIndex m) n := by
      rw [Finset.mem_image]
      have h2 (k : Occurrence v.1.1.2) : Splits v m i k P Q ↔ Cut v (occurrenceLoop i) (P493.occurrenceIndex m) (P493.occurrenceIndex k) := by
        unfold Cut Splits
        rw [no_at, no_at]
        have a1 : k ≠ i ↔ occurrenceLoop k ≠ occurrenceLoop i := not_congr ⟨fun e => by rw [e], loop_inj hv⟩
        have a2 : k ≠ m ↔ occurrenceLoop k ≠ occurrenceLoop m := not_congr ⟨fun e => by rw [e], loop_inj hv⟩
        rw [← a1, ← a2]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨present_index k, h2, h1, fun h => h3 ?_⟩
          rw [in_iff (hd i k h2.symm) hQ, in_iff (hd m k h1.symm) hP] at h
          exact h.symm
        · rintro ⟨-, h2, h1, h3⟩
          refine ⟨h1, h2, fun h => h3 ?_⟩
          rw [in_iff (hd i k h2.symm) hQ, in_iff (hd m k h1.symm) hP]
          exact h.symm
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (h2 k).1 ((hT k).1 hk)
      · intro h
        obtain ⟨k, rfl, -⟩ := no_present h.1
        exact ⟨k, (hT k).2 ((h2 k).2 h), rfl⟩
    have h3 : (T.image P493.occurrenceIndex).card = T.card := Finset.card_image_of_injective _ (P493.occurrenceIndex_injective _)
    constructor
    · rintro ⟨F, hF, h4⟩
      have : F = T.image P493.occurrenceIndex := Finset.ext fun n => (h4 n).trans (h1 n).symm
      rwa [this, h3] at hF
    · exact fun h => ⟨_, h3.symm ▸ h, h1⟩
  rw [outside_eq hv top hs, key, in_iff (hd i m hi) hQ, in_iff (hd m i hi.symm) hP]
  simp only [hne, false_and, false_or, ne_eq, not_false_eq_true, true_and]

end Formula
end CriticalFK.P1839
