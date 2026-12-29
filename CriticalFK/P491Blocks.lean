import CriticalFK.P491PairMatching

/-! Local loop correspondences assembled through disjoint parts of the limiting decomposition. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

structure LoopBlock {D : S08.Filling} (H : Frame D) (y : LoopDisk) (𝒦 : Set (Set ℂ))
    (S : Set (S09.SourceLoop (capSample H.cap))) (B : Set (Occurrence y.2)) (τ δ ε : ℝ) where
  rel : S09.SourceLoop (capSample H.cap) → Occurrence y.2 → Prop
  right_unique : ∀ a b c, rel a c → rel b c → a = b
  target_mem : ∀ a b, rel a b → b ∈ B
  nonseam : ∀ a b, rel a b → a ≠ capLoop H.cap
  large : ∀ a b, rel a b → τ ≤ (occurrenceLoop b).diameter
  near : ∀ a b, rel a b →
    dLoop (loopOf (H.tour a)) (occurrenceLoop b) < δ ∧
    |(S03.bluePerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 - cutLength y.1.1 (occurrenceLoop b)| < ε ∧
    |(S03.redPerimeter (ST1.representative H.cap.sample.1) a : ℝ) / D.1 - cutLength y.1.1 (occurrenceLoop b)| < ε
  source_small : ∀ a ∈ S, (¬ ∃ b, rel a b) →
    (loopOf (H.tour a)).diameter < ε ∨ InsideOne ε 𝒦 (range (H.tour a))
  target_small : ∀ b ∈ B, (¬ ∃ a, rel a b) →
    (occurrenceLoop b).diameter < ε ∨ InsideOne ε 𝒦 (occurrenceLoop b).trace

lemma loopsNear_of_blocks {D : S08.Filling} {H : Frame D} {y : LoopDisk}
    {𝒦 : Set (Set ℂ)} {τ δ ε : ℝ} {I : Type*}
    {S : I → Set (S09.SourceLoop (capSample H.cap))} {B : I → Set (Occurrence y.2)}
    (M : ∀ i, LoopBlock H y 𝒦 (S i) (B i) τ δ ε)
    (hδ : δ ≤ ε)
    (hgap : ∀ i j : Occurrence y.2, τ ≤ (occurrenceLoop i).diameter →
      τ ≤ (occurrenceLoop j).diameter → i ≠ j → 2*δ < dLoop (occurrenceLoop i) (occurrenceLoop j))
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsource : ∀ a, a ≠ capLoop H.cap → (¬ ∃ i, a ∈ S i) →
      (loopOf (H.tour a)).diameter < ε ∨ InsideOne ε 𝒦 (range (H.tour a)))
    (htarget : ∀ b, (¬ ∃ i, b ∈ B i) →
      (occurrenceLoop b).diameter < ε ∨ InsideOne ε 𝒦 (occurrenceLoop b).trace) :
    LoopsNear ε 𝒦 H y := by
  let R := fun a b => ∃ i, (M i).rel a b
  apply loopsNear_of_pairs R
  · rintro a b c ⟨i,hi⟩ ⟨j,hj⟩
    by_contra hn
    have hh := hgap b c ((M i).large _ _ hi) ((M j).large _ _ hj) hn
    have h1 := (M i).near _ _ hi
    have h2 := (M j).near _ _ hj
    have hd := dist_triangle (occurrenceLoop b) (loopOf (H.tour a)) (occurrenceLoop c)
    rw [dist_comm (occurrenceLoop b) (loopOf (H.tour a))] at hd
    change dLoop _ _ ≤ dLoop _ _ + dLoop _ _ at hd
    linarith [h1.1,h2.1]
  · rintro a b c ⟨i,hi⟩ ⟨j,hj⟩
    have he : i = j := by
      by_contra hn
      exact (disjoint_left.mp (hdis i j hn)) ((M i).target_mem _ _ hi) ((M j).target_mem _ _ hj)
    subst j
    exact (M i).right_unique _ _ _ hi hj
  · rintro a b ⟨i,hi⟩
    exact (M i).nonseam _ _ hi
  · rintro a b ⟨i,hi⟩
    exact ⟨((M i).near _ _ hi).1.trans_le hδ,((M i).near _ _ hi).2⟩
  · intro a ha hne
    by_cases hs : ∃ i, a ∈ S i
    · obtain ⟨i,hi⟩ := hs
      exact (M i).source_small a hi (fun ⟨b,hb⟩ => ha ⟨b,i,hb⟩)
    · exact hsource a hne hs
  · intro b hb
    by_cases ht : ∃ i, b ∈ B i
    · obtain ⟨i,hi⟩ := ht
      exact (M i).target_small b hi (fun ⟨a,ha⟩ => hb ⟨a,i,ha⟩)
    · exact htarget b ht

end CriticalFK.P491
