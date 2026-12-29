import CriticalFK.P227WorldAe
import CriticalFK.P227TwinRead

/-! P227: the finite marker list is complete for all callers and all targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-! ### The records cover the set K -/

theorem pair_at {α : Type*} (f : α → ℝ) {t : ℝ} : ∀ (l : List α) (a : α), f a ≤ t → l ≠ [] → (∃ y ∈ a :: l, t ≤ f y) → (a :: l).Pairwise (fun x y => f x ≤ f y) →
    ∃ u v, (u, v) ∈ (a :: l).zip (a :: l).tail ∧ f u ≤ t ∧ t ≤ f v
  | [], _, _, h, _, _ => absurd rfl h
  | b :: l, a, h1, _, ⟨y, hy, hty⟩, hp => by
    by_cases hb : t ≤ f b
    · exact ⟨a, b, by simp, h1, hb⟩
    · have hb' := (not_le.1 hb).le
      have hp1 := List.pairwise_cons.1 hp
      have hp2 := List.pairwise_cons.1 hp1.2
      have hyl : y ∈ l := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd (hty.trans (hp1.1 b (by simp))) hb
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hty hb
          · exact hy
      obtain ⟨u, v, h, h2⟩ := pair_at f l b hb' (fun e => by simp [e] at hyl) ⟨y, List.mem_cons_of_mem _ hyl, hty⟩ hp1.2
      exact ⟨u, v, by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ h, h2⟩

theorem covered {A : List DirectedPortion} {K : Set Sph} {V : Window} {P : Curve} (hP : P.Simple) (hB : Band A K (onSphere V) P) (R : Set Sph) (f : SphereMap) :
    P.trace ∩ K ⊆ ⋃ r ∈ anchoredReadout K V R f A P, r.portion.trace := by
  rintro z ⟨⟨t, ht, rfl⟩, hz⟩
  have hm : ∀ c, c ∈ sorted A P ↔ c ∈ toks A P := fun c => List.mem_mergeSort
  have hp : (sorted A P).Pairwise fun u v => u.time P ≤ v.time P := by
    have := List.pairwise_mergeSort (le := fun u v : Tok => decide (u.time P ≤ v.time P))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (toks A P)
    simpa [sorted] using this
  have hsrc := (hm _).2 (src_mem (A := A) (P := P))
  have htgt := (hm _).2 (tgt_mem (A := A) (P := P))
  obtain ⟨u, v, h, h1, h2⟩ : ∃ u v, (u, v) ∈ (sorted A P).zip (sorted A P).tail ∧ u.time P ≤ t ∧ t ≤ v.time P := by
    cases hs : sorted A P with
    | nil => rw [hs] at hsrc; simp at hsrc
    | cons a l =>
      rw [hs] at hp hsrc htgt
      refine pair_at (fun u => u.time P) (t := t) l a ?_ ?_ ⟨_, htgt, by rw [time_tgt hP]; exact ht.2⟩ hp
      · have : a.time P ≤ Tok.src.time P := by
          rcases List.mem_cons.1 hsrc with e | e
          · rw [← e]
          · exact (List.pairwise_cons.1 hp).1 _ e
        rw [time_src hP] at this
        exact this.trans ht.1
      · rintro rfl
        have e1 := List.mem_singleton.1 hsrc
        have e2 := List.mem_singleton.1 htgt
        cases e1.trans e2.symm
  have n := sorted_next h
  have hpc : P.run t ∈ piece P u v := mem_image_of_mem _ ⟨h1, h2⟩
  have hin := next_stays' hP hB n ⟨_, hpc, hz⟩
  refine mem_iUnion₂.2 ⟨record R f P u v, ?_, ?_⟩
  · rw [readout_sorted]
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨(u, v), h, rfl⟩, decide_eq_true ⟨?_, ?_⟩⟩
    · show ((P.part _ _).trace ∩ K).Nonempty
      rw [piece_part hP n]; exact ⟨_, hpc, hz⟩
    · show (P.part _ _).trace ⊆ _
      rw [piece_part hP n]; exact hin
  · show _ ∈ (P.part _ _).trace
    rw [piece_part hP n]; exact hpc

theorem read_nil {A : List DirectedPortion} {K : Set Sph} {V : Window} {P : Curve} (hP : P.Simple) (h : Disjoint P.trace K) (R : Set Sph) (f : SphereMap) :
    anchoredReadout K V R f A P = [] := by
  rw [readout_sorted, List.filter_eq_nil_iff]
  intro r hr
  obtain ⟨⟨u, v⟩, hx, rfl⟩ := List.mem_map.1 hr
  have n := sorted_next hx
  simp only [decide_eq_true_eq]
  rintro ⟨⟨z, hz, hzK⟩, -⟩
  have hz' : z ∈ (P.part (u.time P) (v.time P)).trace := hz
  rw [piece_part hP n] at hz'
  obtain ⟨r, hr, rfl⟩ := hz'
  exact Set.disjoint_left.1 h ⟨r, ⟨(Tok.time_spec hP n.left).1.1.trans hr.1, hr.2.trans (Tok.time_spec hP n.right).1.2⟩, rfl⟩ hzK

/-- Markers which are not on the path do not count. -/
theorem read_filter (K : Set Sph) (V : Window) (R : Set Sph) (f : SphereMap) (A : List DirectedPortion) (P : Curve) (p : DirectedPortion → Bool)
    (h : ∀ a ∈ A, markerPoint a ∈ P.trace → p a = true) : anchoredReadout K V R f A P = anchoredReadout K V R f (A.filter p) P := by
  have e : orderedEnds A P = orderedEnds (A.filter p) P := by
    unfold orderedEnds
    rw [List.filter_filter]
    congr 4
    refine List.filter_congr fun a ha => ?_
    by_cases hm : markerPoint a ∈ P.trace
    · simp [hm, h a ha hm]
    · simp [hm]
  unfold anchoredReadout
  rw [e]

/-! ### Small slots -/

variable {K : Set ℂ} {U : Window} {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window}
  {L : List DirectedPortion} {M : Set Sph} {s n : ℕ}

structure Tiny (δ : ℝ) (D : Set ℂ) : Prop where
  comp : IsCompact (closure D)
  near : ∀ x ∈ closure D, ∀ y ∈ closure D, dist x y < δ

theorem tiny_of (h : ¬ A.Big (slotCaller d w.1 s n)) : Tiny Z.δ (points (slotCaller d w.1 s n).node.domain) := by
  unfold Balls.Big at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hn : ∀ x ∈ closure (points (slotCaller d w.1 s n).node.domain), ∀ y ∈ closure (points (slotCaller d w.1 s n).node.domain), dist x y < Z.δ :=
    fun x hx y hy => A.small i x (hi hx) y (hi hy)
  exact ⟨Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_iff.2 ⟨Z.δ, fun x hx y hy => (hn x hx y hy).le⟩), hn⟩

theorem tiny_path {δ : ℝ} (H : SlotAll d w s n) (N : SlotOK M d w s n) (T : Tiny δ (points (slotCaller d w.1 s n).node.domain)) {y : Sph} (hy : y ∈ (slotFan M d w s n).Y) :
    ((slotFan M d w s n).P y).trace ⊆ pt '' closure (points (slotCaller d w.1 s n).node.domain) := by
  intro z hz
  have hc : z ∈ closure (callerRegion w s n) := by
    have := (slot_ok N).inside y hy z hz
    rw [slot_region] at this
    exact this.elim (fun h => subset_closure h) fun h => frontier_subset_closure h
  rw [(region_bounded H T.comp).1] at hc
  exact closure_minimal (image_mono subset_closure) (T.comp.image OnePoint.continuous_coe).isClosed hc

theorem pt_inj {x y : ℂ} (h : pt x = pt y) : x = y := OnePoint.coe_injective h

theorem tiny_in (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : ¬ A.Big (slotCaller d w.1 s n)) {y : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y)
    {C : Set ℂ} {W : Window} (hCW : ∀ x ∈ C, ∀ y, dist x y < Z.δ → y ∈ points W) (h : (((slotFan (Mk L) d w s n).P y).trace ∩ pt '' C).Nonempty) :
    ((slotFan (Mk L) d w s n).P y).trace ⊆ onSphere W := by
  have T := tiny_of hb
  have hP := tiny_path (H.slots s n hp).all (N.ok s n hp) T hy
  obtain ⟨z, hz, x, hx, rfl⟩ := h
  obtain ⟨x', hx', e⟩ := hP hz
  obtain rfl := pt_inj e
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hP hz
  exact ⟨v, hCW x' hx v (T.near _ hx' _ hv), rfl⟩

/-- The two inner bands hold for all slots. -/
theorem cross_every (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) {y : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) :
    Cross L (pt '' closure (points Z.V)) (onSphere Z.V₁) ((slotFan (Mk L) d w s n).P y) ∧ Cross L (pt '' K) (onSphere Z.V) ((slotFan (Mk L) d w s n).P y) := by
  by_cases hb : A.Big (slotCaller d w.1 s n)
  · exact ⟨N.cross s n hp hb (_, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) y hy, N.cross s n hp hb (_, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) y hy⟩
  · exact ⟨fun s hs t ht h1 h2 => absurd (tiny_in H N hp hb hy Z.nearV ⟨_, ⟨s, hs, rfl⟩, h1⟩ ⟨t, ht, rfl⟩) h2,
      fun s hs t ht h1 h2 => absurd (tiny_in H N hp hb hy Z.nearK ⟨_, ⟨s, hs, rfl⟩, h1⟩ ⟨t, ht, rfl⟩) h2⟩

theorem frontier_in (V : Window) (h : IsCompact (closure (points V))) : frontier (onSphere V) ⊆ pt '' closure (points V) :=
  frontier_subset_closure.trans (closure_on h).subset

theorem frontier_out (V : Window) : ∀ z ∈ frontier (onSphere V), z ∉ onSphere V := fun z hz h => by
  rw [(P223.open_on V).frontier_eq] at hz; exact hz.2 h

/-- A passage runs through a marker. -/
theorem passage_marker {P : Curve} {I E C N : Set Sph} (hC : Cross L C N P) (hI : frontier I ⊆ C) (hE : ∀ z ∈ frontier E, z ∉ N) {a b : ℝ} (h : IsPassage I E P a b) :
    ∃ x ∈ L, Traverses P x a b := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  have ma : a ∈ unitInterval := ⟨h0, h1.le.trans h2⟩
  have mb : b ∈ unitInterval := ⟨h0.trans h1.le, h2⟩
  have no : ∀ x, ¬ Traverses P x b a := by rintro x ⟨u, v, j1, j2, j3, -⟩; linarith
  rcases h3 with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · obtain ⟨x, hx, hh | hh⟩ := hC a ma b mb (hI k1) (hE _ k2)
    · exact ⟨x, hx, hh⟩
    · exact absurd hh (no x)
  · obtain ⟨x, hx, hh | hh⟩ := hC b mb a ma (hI k1) (hE _ k2)
    · exact absurd hh (no x)
    · exact ⟨x, hx, hh⟩

theorem exterior_every (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) :
    ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ).map (w.1.quantum s n).embed, y ∉ onSphere Z.V →
      anchoredReadout (pt '' K) Z.V (callerRegion w s n) (callerChart w s n y) L (fanPortion d w s n y) ∈ (targetReadout d w s n (pt '' K) Z.V U L).exteriorPortions := by
  have Nk := N.ok s n hp
  let p : DirectedPortion → Bool := fun a => decide (markerPoint a ∈ callerRegion w s n)
  have hext := H.ext s n hp U (L.filter p) fun a ha => of_decide_eq_true (List.mem_filter.1 ha).2
  filter_upwards [hext, own Nk] with y h1 h2 hy
  obtain ⟨j, hj, hr⟩ := h1 hy
  refine ⟨j, hj, ?_⟩
  have key : ∀ z ∈ (slotFan (Mk L) d w s n).Y, z ∉ onSphere Z.V → ∀ R f, anchoredReadout (pt '' K) Z.V R f L (fanPortion d w s n z) =
      anchoredReadout (pt '' K) Z.V R f (L.filter p) (fanPortion d w s n z) := fun z hz hzV R f => by
    rw [← slot_path Nk hz]
    by_cases hb : A.Big (slotCaller d w.1 s n)
    · refine read_filter _ _ _ _ _ _ p fun a ha hm => decide_eq_true ?_
      have := (((N.clean s n hp hb).clean a ha).2 z hz hm).1
      rwa [slot_region] at this
    · have hd : Disjoint ((slotFan (Mk L) d w s n).P z).trace (pt '' K) := by
        by_contra hh
        refine hzV (tiny_in H N hp hb hz Z.nearK (Set.not_disjoint_iff_nonempty_inter.1 hh) ⟨1, ⟨zero_le_one, le_rfl⟩, (slot_ok Nk).finish z hz⟩)
      rw [read_nil ((slot_ok Nk).simple z hz) hd, read_nil ((slot_ok Nk).simple z hz) hd]
  exact (key y h2 hy _ _).trans (hr.trans (key _ (slot_test Nk j) hj _ _).symm)

/-- **The list is complete.** -/
theorem anchors_complete (H : World d w Z A O) (N : Marks d w Z A L) : AnchorsComplete d w K Z.V U L := by
  intro s n hp
  have Nk := N.ok s n hp
  have good : ∀ y ∈ (slotFan (Mk L) d w s n).Y, (∀ a b, IsPassage (onSphere Z.V) (onSphere U) (fanPortion d w s n y) a b → ∃ A ∈ L, Traverses (fanPortion d w s n y) A a b) ∧
      (fanPortion d w s n y).trace ∩ (pt '' K) ⊆ ⋃ r ∈ anchoredReadout (pt '' K) Z.V (callerRegion w s n) (callerChart w s n y) L (fanPortion d w s n y), r.portion.trace := by
    intro y hy
    obtain ⟨c1, c2⟩ := cross_every H N hp hy
    have hP := (slot_ok Nk).simple y hy
    rw [← slot_path Nk hy]
    refine ⟨fun a b h => passage_marker c1 (frontier_in Z.V Z.kV) (fun z hz hh => frontier_out U z hz ?_) h, covered hP (c2.band hP) _ _⟩
    exact image_mono (Z.s1.trans (Z.s2.trans (Z.s3.trans Z.s4))) hh
  refine ⟨fun j => good _ (slot_test Nk j), ?_⟩
  filter_upwards [own Nk, exterior_every H N hp] with y h1 h2
  exact ⟨good y h1, h2⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.covered
#print axioms CriticalFK.P227.anchors_complete
