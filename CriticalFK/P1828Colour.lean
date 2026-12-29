import CriticalFK.P1828Match
import CriticalFK.P170Nest

/-! P1828: the colours of two loops which stay large are settled together (`colour_settled`): the loops between them which separate
them are, from some size on, approximations of finitely many fixed loops of the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 ST3 S09 P539

abbrev Map (z : PalmSample) := ST1.representative z.2.1.1.1
abbrev Loops (z : PalmSample) := ST1.Interface (Map z).1.val (Map z).2

/-- The same map with another central loop. -/
def retarget (z : PalmSample) (L : Loops z) : PalmSample := ⟨z.1, (z.2.1, L.out)⟩

theorem retarget_loop (z : PalmSample) (L : Loops z) : (markedLoop (retarget z L)).loop = L := Quot.out_eq L

/-- The loop L, run through by η, seen in the placement H. -/
def Tours (z : PalmSample) (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (L : Loops z) (η : ParametrizedLoop) : Prop :=
  Function.Injective η ∧ range η = H '' ST1.interfaceTrace (Map z).1.val (Map z).2 L

theorem Tours.runs {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {L : Loops z} {η : ParametrizedLoop} (h : Tours z H L η) :
    P705.Runs (retarget z L) H η := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact congrArg (fun K => H '' ST1.interfaceTrace (Map z).1.val (Map z).2 K) (retarget_loop z L).symm

theorem retarget_mass (z : PalmSample) (L : Loops z) : P705.blueMass (retarget z L) = S03.blueArea (Map z) L :=
  congrArg (fun K => (ST1.area (Map z).1.val (S03.blueSide (Map z) K)).toReal) (retarget_loop z L)

theorem Tours.side {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {L : Loops z} {η : ParametrizedLoop} (h : Tours z H L η)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ (loopOf η).trace) : ∃ c, H '' S03.blueSide (Map z) L = S08.sideDomain (loopOf η) c := by
  obtain ⟨c, hc⟩ := blue_side h.runs hi
  exact ⟨c, (congrArg (fun K => H '' S03.blueSide (Map z) K) (retarget_loop z L)).symm.trans hc⟩

theorem Tours.trace {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {L : Loops z} {η : ParametrizedLoop} (h : Tours z H L η) :
    (loopOf η).trace = H '' ST1.interfaceTrace (Map z).1.val (Map z).2 L := (trace_loopOf η).trans h.2

theorem Tours.component {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {L : Loops z} {η : ParametrizedLoop} (h : Tours z H L η) :
    ∃ p, H '' S03.blueSide (Map z) L = connectedComponentIn (loopOf η).traceᶜ p := by
  have hx := corner_off (Map z) L L.out
  refine ⟨H (ST1.flagInclusion (Map z).1.val L.out (ST1.triangleCorner 0)), ?_⟩
  exact (H.image_connectedComponentIn hx).trans (congrArg (fun T => connectedComponentIn T _)
        ((image_compl_eq H.bijective).trans (congrArg compl h.trace.symm)))

/-- A point is on the blue side if and only if its place is on the image of this side. -/
theorem moved {z : PalmSample} (H : Source (markOf z).1 ≃ₜ ST3.Sphere) (L : Loops z) (x : Source (markOf z).1) :
    H x ∈ H '' S03.blueSide (Map z) L ↔ x ∈ S03.blueSide (Map z) L := H.injective.mem_set_image

/-- Different loops of one map are disjoint. -/
theorem Tours.disjoint {z : PalmSample} {H : Source (markOf z).1 ≃ₜ ST3.Sphere} {L K : Loops z} {η ζ : ParametrizedLoop}
    (h : Tours z H L η) (h' : Tours z H K ζ) (hn : L ≠ K) : Disjoint (loopOf η).trace (loopOf ζ).trace := by
  rw [h.trace, h'.trace, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  rw [H.injective e] at hy
  exact hn (P191.interface_eq _ hx hy)

/-- A side with a settled point of settled colour is settled. -/
theorem settle {X : ℕ → Set ST3.Sphere} {ζ : ℕ → Loop} {p : ℕ → ST3.Sphere} {s : Bool} {R : Prop} (hs : ∀ j, (ζ j).IsSimple)
    (hi : ∀ᶠ j in atTop, (OnePoint.infty : ST3.Sphere) ∉ (ζ j).trace) (h : ∀ᶠ j in atTop, ∃ b, X j = S08.sideDomain (ζ j) b)
    (hp : ∀ᶠ j in atTop, p j ∈ S08.sideDomain (ζ j) s) (hR : ∀ᶠ j in atTop, (p j ∈ X j ↔ R)) :
    ∃ b, ∀ᶠ j in atTop, X j = S08.sideDomain (ζ j) b := by
  refine ⟨if R then s else !s, ?_⟩
  filter_upwards [hi, h, hp, hR] with j h1 ⟨b, h2⟩ h3 h4
  rw [h2, side_unique (hs j) h1 h3] at h4
  rw [h2]
  by_cases hr : R
  · rw [ite_eq_left hr, h4.2 hr]
  · rw [ite_eq_right hr]
    have : s ≠ b := fun h => hr (h4.1 h)
    cases s <;> cases b <;> simp_all

variable {z : ℕ → PalmSample} {S : SphereMarked} {H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere}

/-- The loops of the finite maps with a choice of the approximations of the loops of the limit. -/
structure Chosen (z : ℕ → PalmSample) (S : SphereMarked) (H : ∀ j, Source (markOf (z j)).1 ≃ₜ ST3.Sphere)
    (η : ∀ j, Loops (z j) → ParametrizedLoop) (c : ∀ j, Occurrence S.1.1.2 → Loops (z j)) : Prop where
  tour : ∀ j L, Tours (z j) (H j) L (η j L)
  conv : ∀ k, Tendsto (fun j => loopOf (η j (c j k))) atTop (𝓝 (occurrenceLoop k))
  large : ∀ ε > 0, ∀ᶠ j in atTop, ∀ K, ε < (loopOf (η j K)).diameter → ∃ k, ε / 2 < (occurrenceLoop k).diameter ∧ K = c j k
  simple : ∀ k : Occurrence S.1.1.2, (occurrenceLoop k).IsSimple
  plane : ∀ k : Occurrence S.1.1.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop k).trace
  apart : ∀ k l : Occurrence S.1.1.2, k ≠ l → Disjoint (occurrenceLoop k).trace (occurrenceLoop l).trace

namespace Chosen
variable {η : ∀ j, Loops (z j) → ParametrizedLoop} {c : ∀ j, Occurrence S.1.1.2 → Loops (z j)} (h : Chosen z S H η c)
include h

theorem inj {k l : Occurrence S.1.1.2} (hn : k ≠ l) : occurrenceLoop k ≠ occurrenceLoop l := fun e => by
  have := h.apart k l hn
  rw [e, disjoint_self] at this
  exact (P170.trace_nonempty _).ne_empty this

theorem ne {k l : Occurrence S.1.1.2} (hn : k ≠ l) : ∀ᶠ j in atTop, c j k ≠ c j l :=
  ((h.conv k).prodMk_nhds (h.conv l)).eventually
    (isClosed_diagonal.isOpen_compl.mem_nhds (show (occurrenceLoop k, occurrenceLoop l) ∈ (diagonal Loop)ᶜ from h.inj hn)) |>.mono
      fun j h1 e => h1 (by change loopOf _ = loopOf _; rw [e])

theorem finite_plane (k : Occurrence S.1.1.2) : ∀ᶠ j in atTop, (OnePoint.infty : ST3.Sphere) ∉ (loopOf (η j (c j k))).trace :=
  (h.conv k).eventually (P191.trace_open_plane.mem_nhds (h.plane k))

theorem sides (k : Occurrence S.1.1.2) : ∀ᶠ j in atTop, ∃ b, H j '' S03.blueSide (Map (z j)) (c j k) =
    S08.sideDomain (loopOf (η j (c j k))) b := (h.finite_plane k).mono fun j hj => (h.tour j _).side hj

theorem point (k : Occurrence S.1.1.2) {p : ℕ → ST3.Sphere} {q : ST3.Sphere} (hp : Tendsto p atTop (𝓝 q)) {b : Bool}
    (hb : q ∈ S08.sideDomain (occurrenceLoop k) b) : ∀ᶠ j in atTop, p j ∈ S08.sideDomain (loopOf (η j (c j k))) b :=
  P705.mark_side (h.simple k) (h.plane k) (fun j => (h.tour j _).1) (h.conv k) hp hb

/-- Whether a fixed loop of the limit separates two settled points is settled. -/
theorem separates (k : Occurrence S.1.1.2) {p q : ∀ j, Source (markOf (z j)).1} {P Q : ST3.Sphere}
    (hp : Tendsto (fun j => H j (p j)) atTop (𝓝 P)) (hq : Tendsto (fun j => H j (q j)) atTop (𝓝 Q))
    (hP : P ∉ (occurrenceLoop k).trace) (hQ : Q ∉ (occurrenceLoop k).trace) :
    ∀ᶠ j in atTop, ((p j ∈ S03.blueSide (Map (z j)) (c j k) ↔ q j ∈ S03.blueSide (Map (z j)) (c j k)) ↔
      (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)) := by
  obtain ⟨s, hs⟩ := side_exists (h.simple k) (h.plane k) hP
  obtain ⟨t, ht⟩ := side_exists (h.simple k) (h.plane k) hQ
  filter_upwards [h.finite_plane k, h.sides k, h.point k hp hs, h.point k hq ht] with j h1 ⟨b, h2⟩ h3 h4
  have hj : (loopOf (η j (c j k))).IsSimple := ⟨_, rfl, (h.tour j _).1⟩
  have a := (moved (H j) (c j k) (p j)).symm.trans ((iff_of_eq (congrArg (H j (p j) ∈ ·) h2)).trans (side_unique (c := b) hj h1 h3))
  have a' := (moved (H j) (c j k) (q j)).symm.trans ((iff_of_eq (congrArg (H j (q j) ∈ ·) h2)).trans (side_unique (c := b) hj h1 h4))
  refine (iff_congr (iff_congr a a') (iff_congr (side_unique (h.simple k) (h.plane k) hs)
    (side_unique (h.simple k) (h.plane k) ht))).2 ?_
  cases s <;> cases t <;> cases b <;> simp

theorem trace_seq (k : Occurrence S.1.1.2) : ∃ (P : ST3.Sphere) (p : ∀ j, Source (markOf (z j)).1), P ∈ (occurrenceLoop k).trace ∧
    (∀ j, p j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j k)) ∧ Tendsto (fun j => H j (p j)) atTop (𝓝 P) := by
  obtain ⟨P, hP⟩ := P170.trace_nonempty (occurrenceLoop k)
  obtain ⟨p, h1, h2⟩ := trace_point (h.conv k) hP
  choose q h3 h4 using fun j => (h.tour j (c j k)).trace.le (h1 j)
  exact ⟨P, q, hP, h3, h2.congr fun j => (h4 j).symm⟩

/-- The number of the loops between two chosen loops is settled. -/
theorem count {i m : Occurrence S.1.1.2} {p q : ∀ j, Source (markOf (z j)).1} {P Q : ST3.Sphere}
    (hfin : ∀ ε > 0, {k : Occurrence S.1.1.2 | ε < (occurrenceLoop k).diameter}.Finite)
    (hi : 0 < (occurrenceLoop i).diameter) (hm : 0 < (occurrenceLoop m).diameter)
    (hP : P ∈ (occurrenceLoop i).trace) (hQ : Q ∈ (occurrenceLoop m).trace)
    (p1 : ∀ j, p j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j i))
    (q1 : ∀ j, q j ∈ ST1.interfaceTrace (Map (z j)).1.val (Map (z j)).2 (c j m))
    (hp : Tendsto (fun j => H j (p j)) atTop (𝓝 P)) (hq : Tendsto (fun j => H j (q j)) atTop (𝓝 Q)) :
    ∃ N : ℕ, ∀ᶠ j in atTop, (between (Map (z j)) (c j i) (c j m) (p j) (q j)).card = N := by
  set r := min (occurrenceLoop i).diameter (occurrenceLoop m).diameter / 4 with hr
  have r0 : 0 < r := by have := lt_min hi hm; positivity
  obtain ⟨ε, hε, hsm⟩ := small_separate r0
  let F := (hfin (ε / 2) (half_pos hε)).toFinset
  let T := F.filter fun k => k ≠ i ∧ k ≠ m ∧
    ¬ (P ∈ S08.sideDomain (occurrenceLoop k) false ↔ Q ∈ S08.sideDomain (occurrenceLoop k) false)
  have big {k : Occurrence S.1.1.2} (hk : 4 * r ≤ (occurrenceLoop k).diameter) : ∀ᶠ j in atTop, 2 * r < (loopOf (η j (c j k))).diameter := by
    have h1 := (h.conv k).eventually (Metric.ball_mem_nhds _ (half_pos r0))
    filter_upwards [h1] with j hj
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
  refine ⟨T.card, ?_⟩
  filter_upwards [e1, e2, h.large ε hε, big (k := i) (by rw [hr]; linarith [min_le_left (occurrenceLoop i).diameter (occurrenceLoop m).diameter]),
    big (k := m) (by rw [hr]; linarith [min_le_right (occurrenceLoop i).diameter (occurrenceLoop m).diameter])] with j h1 h2 h3 h4 h5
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

/-- If the colour of one loop is settled, so is the colour of every other one. -/
theorem colour_settled (hfin : ∀ ε > 0, {k : Occurrence S.1.1.2 | ε < (occurrenceLoop k).diameter}.Finite)
    (hpos : ∀ k : Occurrence S.1.1.2, 0 < (occurrenceLoop k).diameter) {i : Occurrence S.1.1.2} {b : Bool}
    (hb : ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j i) = S08.sideDomain (loopOf (η j (c j i))) b) (m : Occurrence S.1.1.2) :
    ∃ b, ∀ᶠ j in atTop, H j '' S03.blueSide (Map (z j)) (c j m) = S08.sideDomain (loopOf (η j (c j m))) b := by
  by_cases hmi : i = m
  · exact ⟨b, hmi ▸ hb⟩
  obtain ⟨P, p, hP, p1, p2⟩ := h.trace_seq i
  obtain ⟨Q, q, hQ, q1, q2⟩ := h.trace_seq m
  obtain ⟨N, hN⟩ := h.count hfin (hpos i) (hpos m) hP hQ p1 q1 p2 q2
  obtain ⟨s, hs⟩ := side_exists (h.simple m) (h.plane m) (disjoint_left.1 (h.apart i m hmi) hP)
  obtain ⟨t, ht⟩ := side_exists (h.simple i) (h.plane i) (disjoint_left.1 (h.apart m i (Ne.symm hmi)) hQ)
  refine settle (p := fun j => H j (p j)) (s := s) (R := (Even N ↔ t = b)) (fun j => ⟨_, rfl, (h.tour j _).1⟩) (h.finite_plane m)
    (h.sides m) (h.point m p2 hs) ?_
  filter_upwards [hN, hb, h.finite_plane i, h.point i q2 ht, h.ne hmi] with j h1 h2 h3 h4 h5
  have h6 := pair_parity (P84.side_facts P70.U3_tutte_of (z j).2.1.1.1) (sides_exist (z j).2.1.1.1) h5 (p1 j) (q1 j)
  have a := (moved (H j) (c j i) (q j)).symm.trans ((iff_of_eq (congrArg (H j (q j) ∈ ·) h2)).trans
    (side_unique (c := b) ⟨_, rfl, (h.tour j _).1⟩ h3 h4))
  have h7 : Even N ↔ (t = b ↔ p j ∈ S03.blueSide (Map (z j)) (c j m)) :=
    (iff_of_eq (congrArg Even h1)).symm.trans (h6.trans (iff_congr a Iff.rfl))
  refine (moved (H j) (c j m) (p j)).trans ?_
  tauto

end Chosen
end CriticalFK.P1828
#print axioms CriticalFK.P1828.Chosen.colour_settled
