import CriticalFK.P1914Move

/-! P1915: if the charts of all stages are changed by one affine map, the passage profiles are the moved profiles. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 P705 P1914

/-- The regions of c with buffer l go into those of c' with buffer k under A. -/
def Carry (A : ST1.Sphere ≃ₜ ST1.Sphere) (c : TestCode) (l : ℕ) (c' : TestCode) (k : ℕ) : Prop :=
  List.Forall₂ (fun r r' => MapsTo A (region r (slack l)) (region r' (slack k))) c.1 c'.1 ∧
  MapsTo A (region c.2.1 (slack l)) (region c'.2.1 (slack k)) ∧
  List.Forall₂ (fun t t' : ℕ × ℕ × RegionCode => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
    MapsTo A (region t.2.2 (slack l)) (region t'.2.2 (slack k))) c.2.2 c'.2.2

theorem carry_accepts {A : ST1.Sphere ≃ₜ ST1.Sphere} {c c' : TestCode} {k l : ℕ} (h : Carry A c l c' k) {p : ℝ → ST1.Sphere}
    (hp : (bufferedTest c l).Accepts p) : (bufferedTest c' k).Accepts fun t => A (p t) := by
  obtain ⟨v, h1, h2, h3, h4⟩ := hp
  have hn : c'.1.length = c.1.length := h.1.length_eq.symm
  have im : ∀ {s : Set ℝ} {C D : Set ST1.Sphere}, p '' s ⊆ C → MapsTo A C D → (fun t => A (p t)) '' s ⊆ D := by
    rintro s C D hC hD _ ⟨t, ht, rfl⟩
    exact hD (hC (mem_image_of_mem _ ht))
  refine ⟨fun i => v (Fin.cast hn i), fun i j hij => h1 hij, fun i => ⟨(h2 _).1, ?_⟩, im h3 h.2.1, fun q hq => ?_⟩
  · have h5 := h.1.get (i := i.1) (hn ▸ i.2) i.2
    exact h5 (h2 (Fin.cast hn i)).2
  · obtain ⟨t', ht', he⟩ := List.mem_filterMap.1 hq
    obtain ⟨t, ht, e1, e2, e3⟩ := P546.forall₂_right h.2.2 ht'
    by_cases hc : t'.1 < c'.1.length ∧ t'.2.1 < c'.1.length
    · rw [dite_eq_left hc] at he
      obtain rfl := Option.some.inj he
      have hc' : t.1 < c.1.length ∧ t.2.1 < c.1.length := by rw [e1, e2, ← hn]; exact hc
      have h5 := h4 (⟨t.1, hc'.1⟩, ⟨t.2.1, hc'.2⟩, region t.2.2 (slack l)) (List.mem_filterMap.2 ⟨t, ht, dite_eq_left hc'⟩)
      obtain ⟨n1, n2, R⟩ := t
      obtain ⟨n1', n2', R'⟩ := t'
      dsimp only at e1 e2 e3 h5
      subst e1 e2
      exact ⟨h5.1, im h5.2 e3⟩
    · simp [hc] at he

theorem carry_reads {A : ST1.Sphere ≃ₜ ST1.Sphere} {c c' : TestCode} {k l : ℕ} (h : Carry A c l c' k) {p : ℝ → ST1.Sphere}
    (hp : (bufferedTest c l).Reads p) : (bufferedTest c' k).Reads fun t => A (p t) :=
  ⟨carry_accepts h hp.1, P546.loops_move A h.1.length_eq h.2.2 hp.2⟩

theorem region_carry {z a : ℂ} (ha : a ≠ 0) {c c' : RegionCode} (h : RegionInto z a c c') (k : ℕ) :
    ∃ l, ∀ m, l ≤ m → MapsTo (aff z a ha) (region c (slack m)) (region c' (slack k)) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l, fun m hm y hy => ?_⟩
  have h1 : region c (slack l) ∩ range pt ⊆ aff z a ha ⁻¹' closedRegion c' 0 := by
    rintro _ ⟨hy, w, rfl⟩
    rw [mem_preimage, aff_pt]
    exact (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall : region c' 0 ⊆ closedRegion c' 0) (hl w hy)
  have h2 : Dense (range (pt : ℂ → ST1.Sphere)) := OnePoint.denseRange_coe
  exact closed_region c' (slack_pos k) (closure_minimal h1
    ((closedRegion_compact c' 0).isClosed.preimage (aff z a ha).continuous)
    (h2.open_subset_closure_inter (P571.region_open c _) (region_slack c hm hy)))

theorem carry_of_into {z a : ℂ} (ha : a ≠ 0) {c c' : TestCode} (h : TestInto z a c c') (k : ℕ) :
    ∃ l, Carry (aff z a ha) c l c' k := by
  obtain ⟨n1, h1⟩ := forall₂_end (P := fun m r r' => MapsTo (aff z a ha) (region r (slack m)) (region r' (slack k)))
    (h.1.imp fun _ _ hr => region_carry ha hr k)
  obtain ⟨n2, h2⟩ := region_carry ha h.2.1 k
  obtain ⟨n3, h3⟩ := forall₂_end (P := fun m (t t' : ℕ × ℕ × RegionCode) => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧
      MapsTo (aff z a ha) (region t.2.2 (slack m)) (region t'.2.2 (slack k))) (h.2.2.imp fun _ _ hr => by
    obtain ⟨n, hn⟩ := region_carry ha hr.2.2 k
    exact ⟨n, fun m hm => ⟨hr.1, hr.2.1, hn m hm⟩⟩)
  exact ⟨max n1 (max n2 n3), h1 _ (by simp), h2 _ (by simp), h3 _ (by simp)⟩

section Profiles
variable (x : ℕ → Σ k : ℕ, FiniteSample k) {f f' : ℕ → C(ST1.Sphere, ST1.Sphere)} (T : ℕ → ℝ)

theorem value_carry {z a : ℂ} (ha : a ≠ 0) (h : ∀ j y, f j y = aff z a ha (f' j y)) {q q' k l : ℕ}
    (hc : Carry (aff z a ha) (testCode q) l (testCode q') k) (j : ℕ) :
    (placedPassage x f T).value j q' k ≤ (placedPassage x f' T).value j q l :=
  le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, by
    have h2 := carry_reads hc w.2.2
    change (bufferedTest (testCode q') k).Reads fun t => f j (walkPoint (x j).2 w.1 t)
    simp only [h]; exact h2⟩ le_rfl

theorem profile_le {z a : ℂ} (ha : a ≠ 0) (h : ∀ j y, f j y = aff z a ha (f' j y)) (q : ℕ) :
    movedTest z a (placedPassage x f T).lowerProfile q ≤ (placedPassage x f' T).lowerProfile q ∧
      movedTest z a (placedPassage x f T).upperProfile q ≤ (placedPassage x f' T).upperProfile q := by
  constructor <;> refine iSup₂_le fun q' hq => iSup_le fun k => ?_ <;> obtain ⟨l, hl⟩ := carry_of_into ha hq k
  · exact le_iSup_of_le l (liminf_le_liminf (Eventually.of_forall (value_carry x T ha h hl)))
  · exact le_iSup_of_le l (limsup_le_limsup (Eventually.of_forall (value_carry x T ha h hl)))

theorem moved_mono {β : Type} [CompleteLattice β] {z a : ℂ} {v w : ℕ → β} (h : ∀ q, v q ≤ w q) (q : ℕ) :
    movedTest z a v q ≤ movedTest z a w q := iSup₂_mono fun q' _ => h q'

/-- **The passage profiles in the chart f' = A⁻¹ ∘ f are the profiles in the chart f moved by A.** -/
theorem profile_moved {z a : ℂ} (ha : a ≠ 0) (h : ∀ j y, f j y = aff z a ha (f' j y)) (q : ℕ) :
    (placedPassage x f' T).lowerProfile q = movedTest z a (placedPassage x f T).lowerProfile q ∧
      (placedPassage x f' T).upperProfile q = movedTest z a (placedPassage x f T).upperProfile q := by
  have r := array_regular (A := placedPassage x f' T) fun _ _ _ _ h _ =>
    le_iInf fun w => iInf_le_of_le ⟨w.1, w.2.1, below_reads h w.2.2⟩ le_rfl
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hs : ∀ y, aff (-z / a) a⁻¹ ha' (aff z a ha y) = y := fun y => by
    induction y using OnePoint.rec with
    | infty =>
      have e1 : aff z a ha pole = pole := P38.affineSphere_infty a z ha
      have e2 : aff (-z / a) a⁻¹ ha' pole = pole := P38.affineSphere_infty a⁻¹ (-z / a) ha'
      exact (congrArg _ e1).trans e2
    | coe w =>
      change aff (-z / a) a⁻¹ ha' (aff z a ha (pt w)) = pt w
      rw [aff_pt, aff_pt]; congr 1; field_simp; ring
  have h' : ∀ j y, f' j y = aff (-z / a) a⁻¹ ha' (f j y) := fun j y => by rw [h, hs]
  have b := profile_le x T ha' h'
  refine ⟨le_antisymm ?_ (profile_le x T ha h q).1, le_antisymm ?_ (profile_le x T ha h q).2⟩
  · rw [← there_back ha r.1 q]; exact moved_mono (fun q => (b q).1) q
  · rw [← there_back ha r.2 q]; exact moved_mono (fun q => (b q).2) q

end Profiles

end CriticalFK.P1915
#print axioms CriticalFK.P1915.profile_moved
