import CriticalFK.P1492Walk

/-! P1492: two walks which agree in two time intervals, with a gap between them. The sides of the second map are
followed forward in time: the triangle behind a slot is a copy, or the slot is near, or it is far. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem sd_inj {T : EmbeddedDisk M} (hT : DiskGeometry T) {i j : ℕ} {s} (hi : i < T.filling.1) (hj : j < T.filling.1)
    (h1 : sd T i = some s) (h2 : sd T j = some s) : i = j := by
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨b, hb, e'⟩ := Option.map_eq_some_iff.1 h2
  exact bd_inj T.filling.2 hi hj (ha.trans ((congrArg some (hT.injective (e.trans e'.symm))).trans hb.symm))

theorem base_sides (t : Flag n) : tutteSideTrace M (bs M t) = P872.side M (if t.1.1 ∈ M.2 then 2 else 0) t ∪
    P872.side M (if t.1.1 ∈ M.2 then 2 else 0) (seam M t) := P872.base_trace rfl

theorem corner_side (t : Flag n) (i : Fin 3) : (P872.side M i t).Nonempty := by
  refine ⟨_, triangleCorner (if i = 0 then 1 else 0), ?_, rfl⟩
  fin_cases i <;> simp [barycentric, triangleCorner]

theorem trace_nonempty (s : TutteSide M) : (tutteSideTrace M s).Nonempty := by
  rcases s with t | q
  · exact corner_side t 1
  · obtain ⟨t, rfl⟩ : ∃ t, triangleOf M t = q := ⟨_, P70.triangleOf_triangleFlag M q⟩
    rw [show (.inr (triangleOf M t) : TutteSide M) = bs M t from rfl, base_sides]
    exact (corner_side t _).mono subset_union_left

theorem has_seam {E : EmbeddedDisk M} (h : DiskGeometry E) {t : Flag n} (ht : .inl t ∈ range E.dart) :
    .inl (seam M t) ∈ range E.dart ∧ bs M t ∈ range E.dart := by
  obtain ⟨c, hc, -⟩ := base h ht
  exact ⟨tri_has h (P70.triangleOf_seam M t).symm ht, c, hc⟩

theorem own_seam {T E : EmbeddedDisk M} (hT : DiskGeometry T) (hE : DiskGeometry E) {t : Flag n} (h : Own T E t) : Own T E (seam M t) :=
  ⟨(has_seam hT h.1).1, fun h1 => h.2 (by have := (has_seam hE h1).1; rwa [P70.seam_involutive] at this)⟩

theorem mem_flip {E : EmbeddedDisk M} (h : DiskGeometry E) {s : TutteSide M} (hs : s ∈ range E.dart) : tutteFlip M s ∈ range E.dart := by
  obtain ⟨a, rfl⟩ := hs
  exact ⟨_, h.flip a⟩

theorem behind_last {T : EmbeddedDisk M} (hT : DiskGeometry T) {q : TutteTriangle M} (h1 : .inr q ∈ range T.dart) :
    (∃ t, bs M t = .inr q ∧ .inl t ∈ range T.dart) ∨ ∃ i < T.filling.1, sd T i = some (.inr q) := by
  obtain ⟨a, ha⟩ := h1
  by_cases hs : Slot T.filling.2 a
  · obtain ⟨m, hm, hb⟩ := hs.lt
    exact .inr ⟨m, hm, (sd_some hb).trans (congrArg some ha)⟩
  · exact .inl ⟨_, congrArg Sum.inr (P70.triangleOf_triangleFlag M q), inner_base hT ha hs⟩

/-- The triangle behind a side which is used: used at the same time, or the side is a slot. -/
theorem behind {T E : EmbeddedDisk M} (hT : DiskGeometry T) (hE : DiskGeometry E) {q : TutteTriangle M} (h1 : .inr q ∈ range T.dart)
    (h2 : .inr q ∉ range E.dart) : (∃ t, bs M t = .inr q ∧ Own T E t) ∨ ∃ i < T.filling.1, sd T i = some (.inr q) := by
  rcases behind_last hT h1 with ⟨t, ht, h3⟩ | h
  · exact .inl ⟨t, ht, h3, fun h => h2 (ht ▸ (has_seam hE h).2)⟩
  · exact .inr h

theorem base_trace {t : Flag n} {A : Set (FlagSphere M.1.val)} (h1 : range (flagInclusion M.1.val t) ⊆ A)
    (h2 : range (flagInclusion M.1.val (seam M t)) ⊆ A) : tutteSideTrace M (bs M t) ⊆ A := by
  rw [base_sides]
  exact union_subset ((image_subset_range _ _).trans h1) ((image_subset_range _ _).trans h2)

/-- The data of the two walks: the first from `0` to `W`, with the same steps in `[a, a+n₁)` and `[a+n₁+c, a+n₁+c+n₂)`. -/
structure Two {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
    {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
    (w : Walk M W S C g h f) (w' : Walk M' W' S' C' g' h' f') (a a' n₁ c n₂ : ℕ) (l l' r r' β ζ : ℤ) (Win : ℤ → Prop) (δ : ℤ)
    (near far : Set (FlagSphere M.1.val)) : Prop where
  blue : (S 0).blue = (S' 0).blue
  len : a + n₁ + c + n₂ ≤ W
  len' : a' + n₁ + c + n₂ ≤ W'
  sep : r ≤ l
  sep' : r' ≤ l'
  step₁ : ∀ i < n₁, g' (a'+i) = g (a+i) ∧ (C (a+i)).filling = (C' (a'+i)).filling
  step₂ : ∀ i < n₂, g' (a'+n₁+c+i) = g (a+n₁+c+i) ∧ (C (a+n₁+c+i)).filling = (C' (a'+n₁+c+i)).filling
  lab₁ : ∀ i ≤ n₁, h' (a'+i) - l' = h (a+i) - l ∧ f' (a'+i) - r' = f (a+i) - r ∧ l ≤ h (a+i) ∧ f (a+i) ≤ r
  lab₂ : ∀ i ≤ n₂, h' (a'+n₁+c+i) - l' = h (a+n₁+c+i) - l ∧ f' (a'+n₁+c+i) - r' = f (a+n₁+c+i) - r ∧
    l ≤ h (a+n₁+c+i) ∧ f (a+n₁+c+i) ≤ r
  band : l ≤ β ∧ ζ ≤ r
  low : ∀ x, a + n₁ ≤ x → x ≤ a + n₁ + c → β ≤ h x ∧ f x ≤ ζ
  low' : ∀ x, a' + n₁ ≤ x → x ≤ a' + n₁ + c → β + (l' - l) ≤ h' x ∧ f' x ≤ ζ + (r' - r)
  win : ∀ L, Win L → (∀ x ≤ a, f x ≤ L ∧ L < h x) ∧ (∀ x ≤ a', f' x ≤ L + δ ∧ L + δ < h' x) ∧
    (l ≤ L ∧ δ = l' - l ∨ L < r ∧ δ = r' - r)
  disj : Disjoint near far
  nearSlot₁ : ∀ i < (S (a+n₁)).filling.1, (β ≤ h (a+n₁) - i ∨ h (a+n₁) - i < ζ) → (S (a+n₁)).slotTrace i ⊆ near
  nearSlot₂ : ∀ i < (S (a+n₁+c)).filling.1, (β ≤ h (a+n₁+c) - i ∨ h (a+n₁+c) - i < ζ) → (S (a+n₁+c)).slotTrace i ⊆ near
  gapNear : ∀ x, a + n₁ ≤ x → x < a + n₁ + c → ∀ t, Own (S x) (S (x+1)) t → range (flagInclusion M.1.val t) ⊆ near
  outFar : ∀ x, x < a ∨ a + n₁ + c + n₂ ≤ x ∧ x < W → ∀ t, Own (S x) (S (x+1)) t → range (flagInclusion M.1.val t) ⊆ far
  lastFar : ∀ t, .inl t ∈ range (S W).dart → range (flagInclusion M.1.val t) ⊆ far
  endFar : ∀ s ∈ range (S (a+n₁+c+n₂)).dart, tutteSideTrace M s ⊆ far
  rimFar : ∀ i < (S 0).filling.1, ¬ Win (h 0 - i) → (S 0).slotTrace i ⊆ far

end CriticalFK.P1492
