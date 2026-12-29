import CriticalFK.P1830Plan
import CriticalFK.P1828

/-! P1838: `P1830.Gap5`. The finite approximations `P1828.Chosen` of the loops of the limit settle all colours at once
(`P1828.Chosen.colour_settled`, started at the central loop by `P705.blue_bit`); a finite loop near a loop of the limit is the chosen
one (`near_chosen`); and the loops of the finite map between two chosen loops are, from some index on, the chosen partners of the
loops of the limit which separate the two (`between_card`), so the parity rule of one finite map passes to the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1838
open I01 P704 ST3 S09 P539 P1828

/-- A loop which does not meet K is on the side of K on which one of its points is. -/
theorem trace_side {K L : Loop} (hs : K.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ K.trace) (hd : Disjoint L.trace K.trace)
    {P : ST3.Sphere} (hP : P ∈ L.trace) (b : Bool) : L.trace ⊆ S08.sideDomain K b ↔ P ∈ S08.sideDomain K b := by
  refine ⟨fun h => h hP, fun h => ?_⟩
  have h2 := P495.sideDomains_twoSides hs hi
  have e : connectedComponentIn K.traceᶜ P = S08.sideDomain K b := by
    cases b
    · exact h2.compA h
    · exact h2.symm.compA h
  rw [← e]
  exact (P170.trace_connected L).subset_connectedComponentIn hP (disjoint_left.1 hd)

/-- `P1830.Separates`, read at one point of each loop. -/
theorem separates_iff {K L M : Loop} (hs : K.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ K.trace) (hL : Disjoint L.trace K.trace)
    (hM : Disjoint M.trace K.trace) {P Q : ST3.Sphere} (hP : P ∈ L.trace) (hQ : Q ∈ M.trace) :
    P1830.Separates K L M ↔ ¬ (P ∈ S08.sideDomain K false ↔ Q ∈ S08.sideDomain K false) := by
  unfold P1830.Separates
  simp only [trace_side hs hi hL hP, trace_side hs hi hM hQ]
  obtain ⟨s, h1⟩ := side_exists hs hi (disjoint_left.1 hL hP)
  obtain ⟨t, h2⟩ := side_exists hs hi (disjoint_left.1 hM hQ)
  simp only [side_unique hs hi h1, side_unique hs hi h2]
  cases s <;> cases t <;> simp

variable {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}
  {η : ∀ j, P1828.Loops (z j) → ParametrizedLoop} {c : ∀ j, Occurrence S.1.1.2 → P1828.Loops (z j)}

/-- The number of the loops between two chosen loops is the number of the loops of the limit which separate their limits. -/
theorem between_card (h : Chosen z S H η c) {i m : Occurrence S.1.1.2} {p q : ∀ j, Source (markOf (z j)).1} {P Q : ST3.Sphere}
    (hP : P ∈ (occurrenceLoop i).trace) (hQ : Q ∈ (occurrenceLoop m).trace)
    (p1 : ∀ j, p j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j i))
    (q1 : ∀ j, q j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j m))
    (hp : Tendsto (fun j => H j (p j)) atTop (𝓝 P)) (hq : Tendsto (fun j => H j (q j)) atTop (𝓝 Q)) :
    ∀ᶠ j in atTop, (between (Map (z j)) (c j i) (c j m) (p j) (q j)).card =
      Nat.card {k // k ≠ i ∧ k ≠ m ∧ P1830.Separates (occurrenceLoop k) (occurrenceLoop i) (occurrenceLoop m)} := by
  have hfin := finite_large_occurrences S.1.1.2
  have hi : 0 < (occurrenceLoop i).diameter := occurrence_pos i
  have hm : 0 < (occurrenceLoop m).diameter := occurrence_pos m
  set r := min (occurrenceLoop i).diameter (occurrenceLoop m).diameter / 4 with hr
  have r0 : 0 < r := by have := lt_min hi hm; positivity
  have ri : 4 * r ≤ (occurrenceLoop i).diameter := by rw [hr]; linarith [min_le_left (occurrenceLoop i).diameter (occurrenceLoop m).diameter]
  have rm : 4 * r ≤ (occurrenceLoop m).diameter := by rw [hr]; linarith [min_le_right (occurrenceLoop i).diameter (occurrenceLoop m).diameter]
  obtain ⟨ε, hε, hsm⟩ := small_separate r0
  let F := (hfin (ε / 2) (half_pos hε)).toFinset
  let T := F.filter fun k => k ≠ i ∧ k ≠ m ∧
    ¬ (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)
  -- the separating loops of the limit are large
  have hT : Nat.card {k // k ≠ i ∧ k ≠ m ∧ P1830.Separates (occurrenceLoop k) (occurrenceLoop i) (occurrenceLoop m)} = T.card := by
    refine Nat.subtype_card T fun k => ?_
    simp only [T, Finset.mem_filter]
    by_cases hki : k = i
    · simp [hki]
    by_cases hkm : k = m
    · simp [hkm]
    rw [separates_iff (h.simple k) (h.plane k) (h.apart i k (Ne.symm hki)) (h.apart m k (Ne.symm hkm)) hP hQ]
    refine ⟨fun a => a.2, fun a => ⟨(hfin _ (half_pos hε)).mem_toFinset.2 ?_, a⟩⟩
    by_contra hc
    have hc' : (occurrenceLoop k).diameter ≤ ε / 2 := not_lt.1 hc
    obtain ⟨x, hx⟩ := (P495.sideDomains_twoSides (h.simple k) (h.plane k)).connA.nonempty
    have := hsm (occurrenceLoop k) (hc'.trans (half_le_self hε.le)) _ _ (P170.trace_connected (occurrenceLoop i))
      (P170.trace_connected (occurrenceLoop m)) (h.apart i k (Ne.symm hki)) (h.apart m k (Ne.symm hkm))
      (by change 2 * r < (occurrenceLoop i).diameter; linarith) (by change 2 * r < (occurrenceLoop m).diameter; linarith) x P hP Q hQ
    rw [(P495.sideDomains_twoSides (h.simple k) (h.plane k)).compA hx] at this
    exact a.2.2 this
  rw [hT]
  have big {k : Occurrence S.1.1.2} (hk : 4 * r ≤ (occurrenceLoop k).diameter) : ∀ᶠ j in atTop, 2 * r < (loopOf (η j (c j k))).diameter := by
    filter_upwards [(h.conv k).eventually (Metric.ball_mem_nhds _ (half_pos r0))] with j hj
    linarith [(abs_lt.1 (diam_near _ _ hj)).1]
  have e1 : ∀ᶠ j in atTop, ∀ k ∈ F, ∀ l ∈ insert i (insert m F), k ≠ l → c j k ≠ c j l :=
    (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => by
      by_cases hkl : k = l
      · exact Eventually.of_forall fun _ h => (h hkl).elim
      · exact (h.ne hkl).mono fun _ h _ => h
  have e2 : ∀ᶠ j in atTop, ∀ k ∈ F, k ≠ i → k ≠ m → ((p j ∈ S03.blueSide (Map (z j)) (c j k) ↔ q j ∈ S03.blueSide (Map (z j)) (c j k)) ↔
      (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)) :=
    (Finset.eventually_all _).2 fun k _ => by
      by_cases hk : k ≠ i ∧ k ≠ m
      · exact (h.separates k hp hq (disjoint_left.1 (h.apart i k hk.1.symm) hP)
          (disjoint_left.1 (h.apart m k hk.2.symm) hQ)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ h1 h2 => (hk ⟨h1, h2⟩).elim
  filter_upwards [e1, e2, h.large ε hε, big ri, big rm] with j h1 h2 h3 h4 h5
  have e : between (Map (z j)) (c j i) (c j m) (p j) (q j) = T.image (c j) := by
    ext L
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
    constructor
    · rintro ⟨l1, l2, l3⟩
      have hL : ε < (loopOf (η j L)).diameter := by
        by_contra hc
        obtain ⟨x, hx⟩ := (h.tour j L).component
        have := hsm _ (not_lt.1 hc) _ _ (P170.trace_connected (loopOf (η j (c j i)))) (P170.trace_connected (loopOf (η j (c j m))))
          ((h.tour j _).disjoint (h.tour j L) l1.symm) ((h.tour j _).disjoint (h.tour j L) l2.symm) h4 h5 x
          (H j (p j)) ((h.tour j _).trace ▸ mem_image_of_mem _ (p1 j)) (H j (q j)) ((h.tour j _).trace ▸ mem_image_of_mem _ (q1 j))
        rw [← hx] at this
        exact l3 ((moved (H j) L (p j)).symm.trans (this.trans (moved (H j) L (q j))))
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
  exact h1 k (Finset.mem_filter.1 hk).1 l (by simp [(Finset.mem_filter.1 hl).1]) hne hkl

/-- Finite loops which converge to a loop of the limit along a subsequence are the chosen ones, from some index on. -/
theorem near_chosen (h : Chosen z S H η c) (i : Occurrence S.1.1.2) {r : ℕ → ℕ} (hr : StrictMono r) {e : ∀ j, P1828.Loops (z (r j))}
    (he : Tendsto (fun j => loopOf (η (r j) (e j))) atTop (𝓝 (occurrenceLoop i))) : ∀ᶠ j in atTop, e j = c (r j) i := by
  set d := (occurrenceLoop i).diameter with hd
  have d0 : 0 < d := occurrence_pos i
  have hF := finite_large_occurrences S.1.1.2 (d / 2 / 2) (by positivity)
  have h1 : ∀ᶠ j in atTop, ∀ k ∈ hF.toFinset, k ≠ i → e j ≠ c (r j) k := (Finset.eventually_all _).2 fun k _ => by
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ a => (a hk).elim
    · exact ((he.prodMk_nhds ((h.conv k).comp hr.tendsto_atTop)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (occurrenceLoop i, occurrenceLoop k) ∈ (diagonal Loop)ᶜ from h.inj (Ne.symm hk)))).mono
          fun j a _ b => a (by change loopOf _ = loopOf _; rw [b])
  filter_upwards [h1, hr.tendsto_atTop.eventually (h.large (d / 2) (half_pos d0)),
    he.eventually (Metric.ball_mem_nhds _ (show 0 < d / 4 by positivity))] with j a b g
  obtain ⟨k, hk, hek⟩ := b (e j) (by linarith [(abs_lt.1 (diam_near _ _ g)).1])
  by_cases hki : k = i
  · rw [hek, hki]
  · exact (a k (hF.mem_toFinset.2 hk) hki hek).elim

/-- The colour of the central loop is settled. -/
theorem central_settled (h : Chosen z S H η c) {ζ : ℕ → ParametrizedLoop} (hζ : ∀ j, P705.Runs (z j) (H j) (ζ j))
    (hl : Tendsto (fun j => loopOf (ζ j)) atTop (𝓝 S.2.1)) (hm : Tendsto (fun j => H j ((z j).2.1.1.2.val 0)) atTop (𝓝 (S.1.2 0)))
    (hb : ∀ᶠ j in atTop, (P705.FirstBlue (z j) ↔ markBlue S)) (hG : P705.GoodSample S.1) {i : Occurrence S.1.1.2}
    (hi : occurrenceLoop i = S.2.1) :
    ∃ b, ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i) = S08.sideDomain (loopOf (η j (c j i))) b := by
  have e (j) : loopOf (ζ j) = loopOf (η j (markedLoop (z j)).loop) :=
    P266.loop_of_trace (hζ j).1 (h.tour j _).1 ((hζ j).2.trans (h.tour j _).2.symm)
  have h1 := near_chosen h i strictMono_id (e := fun j => (markedLoop (z j)).loop) (by simpa only [e, hi, id] using hl)
  obtain ⟨s, hs⟩ := side_exists (h.simple i) (h.plane i) (hG.2 i).2.2.1
  refine settle (p := fun j => H j ((z j).2.1.1.2.val 0)) (s := s) (R := markBlue S) (fun j => ⟨_, rfl, (h.tour j _).1⟩)
    (h.finite_plane i) (h.sides i) (h.point i hm hs) ?_
  filter_upwards [h1, hb] with j h2 h3
  refine (moved (H j) (c j i) _).trans (Iff.trans ?_ h3)
  have h4 : (markedLoop (z j)).loop = c j i := h2
  rw [← h4]
  exact Iff.rfl

/-- One sample: the sides and the parity rule. -/
theorem sides_exist_of (h : Chosen z S H η c) {i₀ : Occurrence S.1.1.2} {b : Bool}
    (hb : ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i₀) = S08.sideDomain (loopOf (η j (c j i₀))) b) :
    ∃ s : Occurrence S.1.1.2 → Bool,
      (∀ i, ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i) = S08.sideDomain (loopOf (η j (c j i))) (s i)) ∧
      ∀ i k, i ≠ k → (((occurrenceLoop k).trace ⊆ S08.sideDomain (occurrenceLoop i) (s i) ↔
          (occurrenceLoop i).trace ⊆ S08.sideDomain (occurrenceLoop k) (s k)) ↔
        Even (Nat.card {m // m ≠ i ∧ m ≠ k ∧ P1830.Separates (occurrenceLoop m) (occurrenceLoop i) (occurrenceLoop k)})) := by
  choose s hs using h.colour_settled (finite_large_occurrences S.1.1.2) (fun k => occurrence_pos k) hb
  refine ⟨s, hs, fun i k hik => ?_⟩
  obtain ⟨P, p, hP, p1, p2⟩ := h.trace_seq i
  obtain ⟨Q, q, hQ, q1, q2⟩ := h.trace_seq k
  have dik := h.apart i k hik
  have dki := h.apart k i (Ne.symm hik)
  rw [trace_side (h.simple i) (h.plane i) dki hQ, trace_side (h.simple k) (h.plane k) dik hP]
  obtain ⟨a, ha⟩ := side_exists (h.simple i) (h.plane i) (disjoint_left.1 dki hQ)
  obtain ⟨a', ha'⟩ := side_exists (h.simple k) (h.plane k) (disjoint_left.1 dik hP)
  obtain ⟨j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ((between_card h hP hQ p1 q1 p2 q2).and ((hs i).and ((hs k).and ((h.finite_plane i).and
    ((h.finite_plane k).and ((h.point i q2 ha).and ((h.point k p2 ha').and (h.ne hik)))))))).exists
  have h9 := pair_parity (P84.side_facts P70.U3_tutte_of (z j).2.1.1.1) (sides_exist (z j).2.1.1.1) h8 (p1 j) (q1 j)
  have b1 := (moved (H j) (c j i) (q j)).symm.trans ((iff_of_eq (congrArg (H j (q j) ∈ ·) h2)).trans
    (side_unique (c := s i) ⟨_, rfl, (h.tour j _).1⟩ h4 h6))
  have b2 := (moved (H j) (c j k) (p j)).symm.trans ((iff_of_eq (congrArg (H j (p j) ∈ ·) h3)).trans
    (side_unique (c := s k) ⟨_, rfl, (h.tour j _).1⟩ h5 h7))
  rw [side_unique (h.simple i) (h.plane i) ha, side_unique (h.simple k) (h.plane k) ha', ← h1]
  exact ((iff_congr b1 b2).symm.trans h9.symm)

/-- **`P1830.Gap5`.** -/
theorem Gap5_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1830.Gap5 := by
  intro _ κ Ω _ x hx
  have hD : ∀ᵐ S ∂sphereMarkedLaw, S.1.1.2.IsSimpleDisjoint := P192.marked_of_sample (P := fun y => y.1.2.IsSimpleDisjoint)
    (P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1))
  filter_upwards [P1830.comparison_ae hx, surface_bit hx, surface_ae hx (P705.good_marked hC h9), surface_ae hx hD] with ω h1 h2 h3 h4
  obtain ⟨-, -, -, hF, hm, ⟨ζ, hζ, hl⟩, hM, -⟩ := h1
  have hb := P705.blue_bit (z := fun j => x.primary.finite j ω) hM h3 h2
  obtain ⟨hs, ⟨i₀, hi₀⟩, -⟩ := h3
  obtain ⟨η, c, h⟩ := chosen_of (z := fun j => x.primary.finite j ω) (H := x.primary.placement ω) hF hs h4
  obtain ⟨b, hb'⟩ := central_settled h hζ (tendsto_iff_dist_tendsto_zero.2 hl) (hm 0) hb hs hi₀
  obtain ⟨s, s1, s2⟩ := sides_exist_of h hb'
  refine ⟨s, fun i r hr e η' hη' hl' => ?_, s2⟩
  have e1 (j) : loopOf (η' j) = loopOf (η (r j) (e j)) :=
    P266.loop_of_trace (hη' j).1 (h.tour (r j) (e j)).1 ((hη' j).2.trans (h.tour (r j) (e j)).2.symm)
  simp only [e1] at hl' ⊢
  filter_upwards [near_chosen h i hr hl', hr.tendsto_atTop.eventually (s1 i)] with j a a'
  rw [a]
  exact a'

end CriticalFK.P1838
#print axioms CriticalFK.P1838.Gap5_of
