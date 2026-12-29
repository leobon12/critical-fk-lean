import CriticalFK.P2040Defs
import CriticalFK.P2042Match

/-! P2040, part 2: **two routes from a reference time on** (`Arc`): they run together inside O₁, touch the same loops (`Arc.twin`), and what is left at the end of the arc is what was left at its
beginning without the large loops and without a set which is the same for both (`Arc.free_eq`, `Arc.same_left`, `Arc.same_big`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)

theorem open_on (V : Window) : IsOpen (onSphere V) := P202.isOpen_onSphere V

theorem closure_on {V O : Window} (h : Inside V O) : closure (onSphere V) ⊆ onSphere O := by
  have hc : IsCompact (pt '' closure (points V)) := h.1.image OnePoint.continuous_coe
  exact (closure_minimal (image_mono subset_closure) hc.isClosed).trans (image_mono h.2)

theorem on_mono {V O : Window} (h : Inside V O) : onSphere V ⊆ onSphere O := subset_closure.trans (closure_on h)

/-- Two sets with the same points in an open set V have the same closure there. -/
theorem closure_same {A A' V : Set Sph} (hV : IsOpen V) (e : A' ∩ V = A ∩ V) {z : Sph} (hz : z ∈ V) : z ∈ closure A' ↔ z ∈ closure A := by
  have key : ∀ {A A' : Set Sph}, A' ∩ V = A ∩ V → z ∈ closure A' → z ∈ closure A := fun {A A'} e h => by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff_nhds.1 h (t ∩ V) (inter_mem ht (hV.mem_nhds hz))
    exact ⟨y, hy.1, (e.subset ⟨hyA, hy.2⟩).1⟩
  exact ⟨key e, key e.symm⟩

/-- The two routes run together inside O₁ from the times a, b to the times u, γ. -/
structure Arc (O₁ O : Window) (w : Full) (V : Visits) (n j : ℕ) (a u : ℝ≥0) (w' : Full) (V' : Visits) (m k : ℕ) (b γ : ℝ≥0) : Prop where
  left : Visited V n
  right : Visited V' m
  look : Look O w.2 n w'.2 m
  lt : a < u
  lt' : b < γ
  alive : (u : ℝ≥0∞) < life w.2 n j
  alive' : (γ : ℝ≥0∞) < life w'.2 m k
  here : ∀ v ∈ Icc a u, track w.2 n j v ∈ onSphere O₁
  forth : ∀ v ∈ Icc a u, ∃ v' ∈ Icc b γ, track w.2 n j v = track w'.2 m k v'
  back : ∀ v' ∈ Icc b γ, ∃ v ∈ Icc a u, track w.2 n j v = track w'.2 m k v'
  start : track w.2 n j a = track w'.2 m k b
  point : track w.2 n j u = track w'.2 m k γ

theorem look_symm {O : Window} {D E : Data} {n m : ℕ} (h : Look O D n E m) : Look O E m D n :=
  ⟨h.1.symm, fun hi => by obtain ⟨a, b, c, d⟩ := h.2 hi.symm; exact ⟨a.symm, b.symm, c.symm, d.symm⟩⟩

theorem Arc.symm {O₁ O : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {a u b γ : ℝ≥0} (h : Arc O₁ O w V n j a u w' V' m k b γ) : Arc O₁ O w' V' m k b γ w V n j a u where
  left := h.right
  right := h.left
  look := look_symm h.look
  lt := h.lt'
  lt' := h.lt
  alive := h.alive'
  alive' := h.alive
  here v hv := by obtain ⟨x, hx, e⟩ := h.back v hv; rw [← e]; exact h.here x hx
  forth v hv := by obtain ⟨x, hx, e⟩ := h.back v hv; exact ⟨x, hx, e.symm⟩
  back v hv := by obtain ⟨x, hx, e⟩ := h.forth v hv; exact ⟨x, hx, e.symm⟩
  start := h.start.symm
  point := h.point.symm

/-- The loops which are touched on the arc. -/
def touched (D : Data) (n j : ℕ) (a u : ℝ≥0) : Set (Set Sph) := {A | A ∈ loops D n ∧ ∃ v ∈ Icc a u, track D n j v ∈ closure A}

theorem found_split {D : Data} {n j : ℕ} {a u : ℝ≥0} (h : a ≤ u) : found D n j u = found D n j a ∪ touched D n j a u := by
  ext A
  constructor
  · rintro ⟨h1, v, h2, h3⟩
    rcases le_total v a with h4 | h4
    · exact Or.inl ⟨h1, v, h4, h3⟩
    · exact Or.inr ⟨h1, v, ⟨h4, h2⟩, h3⟩
  · rintro (⟨h1, v, h2, h3⟩ | ⟨h1, v, h2, h3⟩)
    · exact ⟨h1, v, h2.trans h, h3⟩
    · exact ⟨h1, v, h2.2, h3⟩

/-- What the arc finds inside O₂. -/
def small (O₂ : Window) (D : Data) (n j : ℕ) (a u : ℝ≥0) : Set Sph := track D n j '' Icc a u ∪ ⋃ A ∈ {A | A ∈ touched D n j a u ∧ closure A ⊆ onSphere O₂}, closure A
/-- The large loops which the arc touches, as one sees them in X. -/
def large (O₂ X : Window) (D : Data) (n j : ℕ) (a u : ℝ≥0) : Set (Set Sph) := (· ∩ onSphere X) '' {A | A ∈ touched D n j a u ∧ ¬closure A ⊆ onSphere O₂}
/-- What is left at the time a, without those large loops whose picture belongs to the list 𝒮. -/
def rest (O₁ O₂ X : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) (𝒮 : Set (Set Sph)) : Set Sph :=
  free D n j a \ ⋃ A ∈ {A | A ∈ bigs O₁ O₂ D n ∧ A ∩ onSphere X ∈ 𝒮}, closure A

section one
variable {O₁ O₂ O X : Window} {w : Full} {V : Visits} {n j : ℕ} {a u : ℝ≥0}

theorem loop_eq (L : LoopFacts w V) (hn : Visited V n) {A B : Set Sph} (hA : A ∈ loops w.2 n) (hB : B ∈ loops w.2 n) (e : A ∩ onSphere X = B ∩ onSphere X)
    (h : (A ∩ onSphere X).Nonempty) : A = B := by
  by_contra hne
  obtain ⟨z, hz⟩ := h
  exact disjoint_left.1 (L.apart n hn A hA B hB hne) (subset_closure hz.1) (subset_closure (e.subset hz).1)

theorem meets_open {A S : Set Sph} (hS : IsOpen S) (h : (closure A ∩ S).Nonempty) : (A ∩ S).Nonempty := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff_nhds.1 h1 S (hS.mem_nhds h2)
  exact ⟨y, hyA, hy⟩

theorem small_sub (h12 : Inside O₁ O₂) (here : ∀ v ∈ Icc a u, track w.2 n j v ∈ onSphere O₁) : small O₂ w.2 n j a u ⊆ onSphere O₂ := by
  rintro z (⟨v, hv, rfl⟩ | hz)
  · exact on_mono h12 (here v hv)
  · obtain ⟨A, hA, hz⟩ := mem_iUnion₂.1 hz
    exact hA.2 hz

/-- **What is left at the end of an arc.** -/
theorem free_eq (L : LoopFacts w V) (hn : Visited V n) (h1X : onSphere O₁ ⊆ onSphere X) (hau : a ≤ u) (here : ∀ v ∈ Icc a u, track w.2 n j v ∈ onSphere O₁) :
    free w.2 n j u = rest O₁ O₂ X w.2 n j a (large O₂ X w.2 n j a u) \ small O₂ w.2 n j a u := by
  have h1 : {A | A ∈ bigs O₁ O₂ w.2 n ∧ A ∩ onSphere X ∈ large O₂ X w.2 n j a u} = {A | A ∈ touched w.2 n j a u ∧ ¬closure A ⊆ onSphere O₂} := by
    ext A
    constructor
    · rintro ⟨⟨hA, hm, hb⟩, B, ⟨hB, hBb⟩, e⟩
      have : A = B := loop_eq L hn hA hB.1 e.symm ((meets_open (open_on O₁) hm).mono (inter_subset_inter_right _ h1X))
      exact this ▸ ⟨hB, hBb⟩
    · rintro ⟨hA, hb⟩
      obtain ⟨v, hv, hz⟩ := hA.2
      exact ⟨⟨hA.1, ⟨_, hz, here v hv⟩, hb⟩, A, ⟨hA, hb⟩, rfl⟩
  have h2 : track w.2 n j '' Iic u = track w.2 n j '' Iic a ∪ track w.2 n j '' Icc a u := by rw [← image_union, Iic_union_Icc_eq_Iic hau]
  unfold rest free hull small
  rw [h1, found_split hau, h2]
  ext z
  simp only [Set.mem_sdiff, mem_union, mem_iUnion, exists_prop, not_or, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h3, ⟨h4, h5⟩, h6⟩
    exact ⟨⟨⟨h3, h4, fun ⟨A, hA, hz⟩ => h6 ⟨A, Or.inl hA, hz⟩⟩, fun ⟨A, hA, hz⟩ => h6 ⟨A, Or.inr hA.1, hz⟩⟩, h5, fun ⟨A, hA, hz⟩ => h6 ⟨A, Or.inr hA.1, hz⟩⟩
  · rintro ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7, h8⟩
    refine ⟨h3, ⟨h4, h7⟩, ?_⟩
    rintro ⟨A, hA | hA, hz⟩
    · exact h5 ⟨A, hA, hz⟩
    · by_cases hb : closure A ⊆ onSphere O₂
      · exact h8 ⟨A, ⟨hA, hb⟩, hz⟩
      · exact h6 ⟨A, ⟨hA, hb⟩, hz⟩

end one

section two
variable {O₁ O₂ O X : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {a u b γ : ℝ≥0}

/-- A loop which is closed off in X is the loop of the other copy. -/
theorem small_same (L : LoopFacts w V) (L' : LoopFacts w' V') (hn : Visited V n) (hm : Visited V' m) {A A' : Set Sph} (hA : A ∈ loops w.2 n) (hA' : A' ∈ loops w'.2 m)
    (e : A' ∩ onSphere X = A ∩ onSphere X) (hc : closure A ⊆ onSphere X) : A' = A :=
  same_inside (L.sub n hn A hA).1 hc (L'.sub m hm A' hA').2.1.isPreconnected (L.sub n hn A hA).2.1.nonempty e

/-- **The loops which are touched on an arc are the same.** -/
theorem Arc.twin (h : Arc O₁ O w V n j a u w' V' m k b γ) (T : SameLoops O₁ O X w V w' V') (h1X : onSphere O₁ ⊆ onSphere X) {A : Set Sph} {v : ℝ≥0} (hv : v ∈ Icc a u)
    (hA : A ∈ loops w.2 n) (hz : track w.2 n j v ∈ closure A) :
    ∃ A' ∈ loops w'.2 m, A' ∩ onSphere X = A ∩ onSphere X ∧ (∃ v' ∈ Icc b γ, track w.2 n j v = track w'.2 m k v' ∧ track w'.2 m k v' ∈ closure A') ∧
      ∀ i i' σ σ' (u u' : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n i → 0 < jump w.2 n i σ u →
        piece w.2 n i σ u = A → 0 < u' → (u' : ℝ≥0∞) < life w'.2 m i' → 0 < jump w'.2 m i' σ' u' → piece w'.2 m i' σ' u' = A' → σ = σ' := by
  obtain ⟨v', hv', e⟩ := h.forth v hv
  obtain ⟨A', h1, h2, h3⟩ := T n m h.left h.right h.look j k v v' (lt_of_le_of_lt (by exact_mod_cast hv.2) h.alive) (lt_of_le_of_lt (by exact_mod_cast hv'.2) h.alive') e
    (h.here v hv) A hA hz
  exact ⟨A', h1, h2, ⟨v', hv', e, by rw [← e]; exact (closure_same (open_on X) h2 (h1X (h.here v hv))).2 hz⟩, h3⟩

theorem Arc.track_eq (h : Arc O₁ O w V n j a u w' V' m k b γ) : track w.2 n j '' Icc a u = track w'.2 m k '' Icc b γ := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨v', hv', e⟩ := h.forth v hv; exact ⟨v', hv', e.symm⟩
  · rintro ⟨v, hv, rfl⟩; obtain ⟨v', hv', e⟩ := h.back v hv; exact ⟨v', hv', e⟩

theorem Arc.small_le (h : Arc O₁ O w V n j a u w' V' m k b γ) (T : SameLoops O₁ O X w V w' V') (L : LoopFacts w V) (L' : LoopFacts w' V') (h1X : onSphere O₁ ⊆ onSphere X)
    (h2X : onSphere O₂ ⊆ onSphere X) : small O₂ w.2 n j a u ⊆ small O₂ w'.2 m k b γ := by
  rintro z (hz | hz)
  · exact Or.inl (h.track_eq ▸ hz)
  · obtain ⟨A, ⟨⟨hA, v, hv, ht⟩, hc⟩, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨A', h1, h2, ⟨v', h3, -, h4⟩, -⟩ := h.twin T h1X hv hA ht
    obtain rfl := small_same L L' h.left h.right hA h1 h2 (hc.trans h2X)
    exact Or.inr (mem_iUnion₂.2 ⟨A', ⟨⟨h1, v', h3, h4⟩, hc⟩, hz⟩)

theorem Arc.large_le (h : Arc O₁ O w V n j a u w' V' m k b γ) (T : SameLoops O₁ O X w V w' V') (L : LoopFacts w V) (L' : LoopFacts w' V') (h1X : onSphere O₁ ⊆ onSphere X)
    (h2X : onSphere O₂ ⊆ onSphere X) : large O₂ X w.2 n j a u ⊆ large O₂ X w'.2 m k b γ := by
  rintro _ ⟨A, ⟨⟨hA, v, hv, ht⟩, hc⟩, rfl⟩
  obtain ⟨A', h1, h2, ⟨v', h3, -, h4⟩, -⟩ := h.twin T h1X hv hA ht
  refine ⟨A', ⟨⟨h1, v', h3, h4⟩, fun hc' => hc ?_⟩, h2⟩
  have := small_same L' L h.right h.left h1 hA h2.symm (hc'.trans h2X)
  rwa [this]

/-- Large loops with one picture cover the same points of X. -/
theorem Arc.big_iff (h : Arc O₁ O w V n j a u w' V' m k b γ) (T : SameLoops O₁ O X w V w' V') (h1X : onSphere O₁ ⊆ onSphere X) {z : Sph} (hz : z ∈ onSphere X)
    (hh : ∃ A ∈ touched w.2 n j a u, z ∈ closure A) : ∃ A ∈ touched w'.2 m k b γ, z ∈ closure A := by
  obtain ⟨A, ⟨hA, v, hv, ht⟩, hzA⟩ := hh
  obtain ⟨A', h1, h2, ⟨v', h3, -, h4⟩, -⟩ := h.twin T h1X hv hA ht
  exact ⟨A', ⟨h1, v', h3, h4⟩, (closure_same (open_on X) h2 hz).2 hzA⟩

end two

end CriticalFK.P2040
