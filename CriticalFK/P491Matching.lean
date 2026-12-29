import CriticalFK.P491ChartLoops

/-! Restricting child matchings to loops of a fixed positive diameter. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

structure LoopMatching {D : S08.Filling} (F : Frame D) (y : LoopDisk)
    (𝒦 : Set (Set ℂ)) (δ ε : ℝ) where
  source : Set (S09.SourceLoop (capSample F.cap))
  target : Set (Occurrence y.2)
  matching : source ≃ target
  nonseam : capLoop F.cap ∉ source
  near : ∀ i : source,
    dLoop (loopOf (F.tour i.val)) (occurrenceLoop (matching i).val) < δ ∧
    |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
      cutLength y.1.1 (occurrenceLoop (matching i).val)| < δ ∧
    |(S03.redPerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
      cutLength y.1.1 (occurrenceLoop (matching i).val)| < δ
  source_small : ∀ i, i ∉ source → i ≠ capLoop F.cap →
    (loopOf (F.tour i)).diameter < ε ∨ InsideOne ε 𝒦 (range (F.tour i))
  target_small : ∀ j, j ∉ target →
    (occurrenceLoop j).diameter < ε ∨ InsideOne ε 𝒦 (occurrenceLoop j).trace

namespace LoopMatching
variable {D : S08.Filling} {F : Frame D} {y : LoopDisk} {𝒦 : Set (Set ℂ)}
  {δ ε : ℝ}

def of_near (h : LoopsNear ε 𝒦 F y) : LoopMatching F y 𝒦 ε ε := by
  choose A B e h₀ h₁ h₂ h₃ using h
  exact ⟨A, B, e, h₀, h₁, h₂, h₃⟩

lemma to_near (M : LoopMatching F y 𝒦 δ ε) (h : δ ≤ ε) : LoopsNear ε 𝒦 F y := by
  refine ⟨M.source, M.target, M.matching, M.nonseam, ?_, M.source_small, M.target_small⟩
  intro i
  exact ⟨(M.near i).1.trans_le h, (M.near i).2.1.trans_le h, (M.near i).2.2.trans_le h⟩

def trimSource (M : LoopMatching F y 𝒦 δ ε) (τ : ℝ) :=
  {i | ∃ hi : i ∈ M.source, τ ≤ (occurrenceLoop (M.matching ⟨i,hi⟩).val).diameter}

def trimTarget (M : LoopMatching F y 𝒦 δ ε) (τ : ℝ) :=
  {j | j ∈ M.target ∧ τ ≤ (occurrenceLoop j).diameter}

def trimEquiv (M : LoopMatching F y 𝒦 δ ε) (τ : ℝ) :
    M.trimSource τ ≃ M.trimTarget τ where
  toFun i := ⟨(M.matching ⟨i.val,i.property.choose⟩).val,
    (M.matching ⟨i.val,i.property.choose⟩).property, i.property.choose_spec⟩
  invFun j := ⟨(M.matching.symm ⟨j.val,j.property.1⟩).val,
    (M.matching.symm ⟨j.val,j.property.1⟩).property, by simpa using j.property.2⟩
  left_inv i := by
    apply Subtype.ext
    change (M.matching.symm (M.matching ⟨i.val,i.property.choose⟩)).val = i.val
    exact congrArg (fun x : M.source => x.val) (M.matching.symm_apply_apply _)
  right_inv j := by
    apply Subtype.ext
    change (M.matching (M.matching.symm ⟨j.val,j.property.1⟩)).val = j.val
    exact congrArg (fun x : M.target => x.val) (M.matching.apply_symm_apply _)

lemma inside_mono {a b : ℝ} (hab : a ≤ b) {S : Set Sphere} :
    InsideOne a 𝒦 S → InsideOne b 𝒦 S := by
  rintro ⟨K,hK,hs⟩
  exact ⟨K,hK,fun z hz => (hs z hz).imp fun _ hu => ⟨hu.1, hu.2.trans_le hab⟩⟩

def trim (M : LoopMatching F y 𝒦 δ ε) (τ ε' : ℝ)
    (hε : ε ≤ ε') (hτ : τ ≤ ε') (hδ : τ + 2 * δ ≤ ε') :
    LoopMatching F y 𝒦 δ ε' where
  source := M.trimSource τ
  target := M.trimTarget τ
  matching := M.trimEquiv τ
  nonseam := fun h => M.nonseam h.choose
  near i := M.near ⟨i.val,i.property.choose⟩
  source_small i hi hseam := by
    by_cases hm : i ∈ M.source
    · left
      have ht : (occurrenceLoop (M.matching ⟨i,hm⟩).val).diameter < τ :=
        lt_of_not_ge (fun ht => hi ⟨hm,ht⟩)
      have hd := (abs_le.mp (diameter_lipschitz
        (loopOf (F.tour i)) (occurrenceLoop (M.matching ⟨i,hm⟩).val))).2
      have hn := (M.near ⟨i,hm⟩).1
      linarith
    · rcases M.source_small i hm hseam with h | h
      · exact Or.inl (h.trans_le hε)
      · exact Or.inr (inside_mono hε h)
  target_small j hj := by
    by_cases hm : j ∈ M.target
    · exact Or.inl ((lt_of_not_ge (fun ht => hj ⟨hm,ht⟩)).trans_le hτ)
    · rcases M.target_small j hm with h | h
      · exact Or.inl (h.trans_le hε)
      · exact Or.inr (inside_mono hε h)

end LoopMatching

lemma large_occurrences_finite (y : LoopDisk) {τ : ℝ} (hτ : 0 < τ) :
    {j : Occurrence y.2 | τ ≤ (occurrenceLoop j).diameter}.Finite :=
  (finite_large_occurrences y.2 (τ / 2) (by positivity)).subset
    (fun j hj => by dsimp at hj ⊢; linarith)

lemma retained_cutLength_bounded (y : LoopDisk) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C ≥ 0, ∀ j : Occurrence y.2, τ ≤ (occurrenceLoop j).diameter →
      |cutLength y.1.1 (occurrenceLoop j)| ≤ C := by
  let S := (large_occurrences_finite y hτ).toFinset
  refine ⟨∑ j ∈ S, |cutLength y.1.1 (occurrenceLoop j)|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro j hj
  exact Finset.single_le_sum (f := fun j => |cutLength y.1.1 (occurrenceLoop j)|)
    (s := S) (a := j) (fun _ _ => abs_nonneg _) (by simpa [S] using hj)

end CriticalFK.P491
