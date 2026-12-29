import CriticalFK.P1302Rings

/-! P1302: the places of the cuts are fixed by the key up to polynomially many choices. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1302
open I01

theorem lists_card {α : Type*} (Q : Finset α) (n : ℕ) :
    {s : List α | s.length = n ∧ ∀ z ∈ s, z ∈ Q}.encard ≤ (Q.card ^ n : ℕ) := by
  have h : {s : List α | s.length = n ∧ ∀ z ∈ s, z ∈ Q} ⊆
      ((Fintype.piFinset fun _ : Fin n => Q).image List.ofFn : Finset (List α)) := by
    rintro s ⟨rfl, hs⟩
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    exact ⟨fun i => s[i], fun i => hs _ (List.getElem_mem i.isLt), by simp⟩
  refine (encard_le_encard h).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.2 (Finset.card_image_le.trans ?_)
  simp

/-- Possible places of one cut. -/
def spots (c : FiniteChartCode) (k : RawChartKey c) (g : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.univ ×ˢ Finset.range (g+1)).image fun q : Finset (Fin c.key.schema.sweeps) × ℕ =>
    (∑ i ∈ q.1, (keyWord c k i.val).length + q.2, 0)) ∪
  ((Finset.univ.image fun q : Finset (Fin c.key.schema.chunks) × Finset (Fin c.key.schema.chunks) =>
    (∑ i ∈ q.1, keyOuter c k i, ∑ i ∈ q.2, keyOuter c k i)) ∪ {(0,0)})

def spotNumber (c : FiniteChartCode) : ℕ :=
  2 ^ c.key.schema.sweeps + (2 ^ c.key.schema.chunks * 2 ^ c.key.schema.chunks + 1)

theorem spots_card (c : FiniteChartCode) (k : RawChartKey c) (g : ℕ) :
    (spots c k g).card ≤ spotNumber c * (g+1) := by
  have h1 : (Finset.univ ×ˢ Finset.range (g+1) :
      Finset (Finset (Fin c.key.schema.sweeps) × ℕ)).card = 2 ^ c.key.schema.sweeps * (g+1) := by
    simp [Finset.card_product]
  have h2 : (Finset.univ : Finset (Finset (Fin c.key.schema.chunks) ×
      Finset (Fin c.key.schema.chunks))).card = 2 ^ c.key.schema.chunks * 2 ^ c.key.schema.chunks := by
    simp
  refine (Finset.card_union_le _ _).trans ?_
  have h3 := (Finset.card_image_le (s := (Finset.univ ×ˢ Finset.range (g+1) :
      Finset (Finset (Fin c.key.schema.sweeps) × ℕ))) (f := fun q =>
        (∑ i ∈ q.1, (keyWord c k i.val).length + q.2, 0)))
  have h4 := Finset.card_union_le ((Finset.univ.image fun q : Finset (Fin c.key.schema.chunks) ×
    Finset (Fin c.key.schema.chunks) => (∑ i ∈ q.1, keyOuter c k i, ∑ i ∈ q.2, keyOuter c k i))) {(0,0)}
  have h5 := (Finset.card_image_le (s := (Finset.univ : Finset (Finset (Fin c.key.schema.chunks) ×
      Finset (Fin c.key.schema.chunks)))) (f := fun q =>
        (∑ i ∈ q.1, keyOuter c k i, ∑ i ∈ q.2, keyOuter c k i)))
  rw [h1] at h3
  rw [h2] at h5
  rw [Finset.card_singleton] at h4
  unfold spotNumber
  nlinarith [h3, h4, h5, Nat.zero_le g,
    Nat.zero_le (2 ^ c.key.schema.chunks * 2 ^ c.key.schema.chunks * g)]

variable {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}

theorem place_spot (hx : c.Realized x P m) (hf : Filled c x P m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) :
    place p ∈ spots c (rawChartKey c x P m)
      (totalSteps (chartCode c x P m) - keySteps c (rawChartKey c x P m)) := by
  have hzero : (0,0) ∈ spots c (rawChartKey c x P m)
      (totalSteps (chartCode c x P m) - keySteps c (rawChartKey c x P m)) := by simp [spots]
  cases hr : p.request with
  | fresh | bridge | face | terminal => simp only [place, hr]; exact hzero
  | sweep a t u =>
    obtain ⟨J, g, hg, h⟩ := (sweep_place hx).2 p hp (by rw [hr]; rfl)
    simp only [place, hr]
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(J,g), ?_, ?_⟩)
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega
    · rw [h]
  | central t u =>
    obtain ⟨J, J', h1, h2⟩ := ring_place hx hf hp (by rw [hr]; rfl)
    rw [hr] at h2
    simp only [MosaicRequest.isJump, Bool.false_eq_true, ite_false] at h2
    simp only [place, hr]
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(J,J'), by simp, ?_⟩))
    rw [h1, h2]
  | chunk a ε t u =>
    obtain ⟨J, J', h1, h2⟩ := ring_place hx hf hp (by rw [hr]; rfl)
    obtain ⟨e, he, -⟩ := jump_facts hx.1 hp (by rw [hr]; rfl)
    rw [hr] at h2
    simp only [MosaicRequest.isJump, ite_true] at h2
    have h3 := h2 e (by simp [he])
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(J,J'), by simp, ?_⟩))
    simp only [place, hr]
    rw [h1, ← h3, he]
    cases hs : e.step <;> simp [ringLength, hs]

/-- THE PLACES ARE FEW. -/
theorem placesFew : PlacesFew := by
  intro c _
  set n := (mosaicRequests c.key.requests).length with hn
  refine ⟨spotNumber c ^ n, n, fun K P k N _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨s, m, o, ho, x, hx, rfl⟩
    rw [← hx.2.2.2.1, ← ho]
    exact (sweep_place hx.1).1
  · have hsub : {s | ∃ m, (Codes c K P m k s N).Nonempty} ⊆
        {s | s.length = n ∧ ∀ z ∈ s, z ∈ spots c k (N - keySteps c k)} := by
      rintro s ⟨m, o, ho, x, hx, rfl⟩
      obtain ⟨h1, -, -, hk, hs, hf⟩ := hx
      refine ⟨?_, fun z hz => ?_⟩
      · rw [← hs]; simp [places, finiteMosaicPieces, hn]
      · rw [← hs] at hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        rw [← ho, ← hk]
        exact place_spot h1 hf hp
    refine (encard_le_encard hsub).trans ((lists_card _ _).trans ?_)
    refine Nat.cast_le.2 ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (spots_card c k _) n

#print axioms placesFew
end CriticalFK.P1302
