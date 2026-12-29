import CriticalFK.P1399Trace
import CriticalFK.P1399Ref

/-! P1399: the contents of a good record are assembled from the cells of its two blocks, its
offsets and one ring; with independent cells of prescribed raw moves the factor has mean at most one. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08

variable (e : PassageCase) (r P : ℝ)

def offsOf (T : SegmentTrace) (t : ℕ) : Offs := fun j a =>
  T.path ((t : ℤ) + if j = 0 then -(innerCut e r : ℤ) else innerCut e r) a - T.path t a

def seamOf (m : ℕ) (x : Cell) : Seam :=
  pairOf (runsOf x) (m - seamFar e P) (m + seamNear e P) (nS e P) (-(seamFar e P : ℤ)) (seamNear e P)

section
variable {W : ℕ} {t : ℕ} (h₁ : outerCut e r false ≤ t) (h₂ : t + outerCut e r true ≤ W)
include h₁ h₂

theorem idx₁ (k : Fin (outerCut e r false - innerCut e r)) : t - outerCut e r false + k < W := by
  have := k.isLt; omega
omit h₁ in
theorem idx₂ (k : Fin (outerCut e r true - innerCut e r)) : t + innerCut e r + k < W := by
  have := k.isLt; omega

def rd₁ (x : Fin W → Cell) : Fin (outerCut e r false - innerCut e r) → Cell := fun k => x ⟨_, idx₁ e r h₁ h₂ k⟩
omit h₁ in
def rd₂ (x : Fin W → Cell) : Fin (outerCut e r true - innerCut e r) → Cell := fun k => x ⟨_, idx₂ e r h₂ k⟩

theorem contents_asm (T : SegmentTrace) (x : Fin W → Cell) (hT : T.steps = List.ofFn x) :
    contents e r P T t = asm e r (rd₁ e r h₁ h₂ x) (rd₂ e r h₂ x) (offsOf e r T t)
      (contents e r P T t).2.2.2.1 := by
  have b1 : T.block (t - outerCut e r false) (outerCut e r false - innerCut e r)
      (-(outerCut e r false : ℤ)) =
      ⟨-(outerCut e r false : ℤ), List.ofFn fun k => plainMove (rd₁ e r h₁ h₂ x k)⟩ := by
    unfold SegmentTrace.block
    congr 1
    apply List.ext_getElem
    · simp [hT]; omega
    · intro i h1 h2; simp [hT, rd₁]
  have b2 : T.block (t + innerCut e r) (outerCut e r true - innerCut e r) (innerCut e r) =
      ⟨innerCut e r, List.ofFn fun k => plainMove (rd₂ e r h₂ x k)⟩ := by
    unfold SegmentTrace.block
    congr 1
    apply List.ext_getElem
    · simp [hT]; omega
    · intro i h1 h2; simp [hT, rd₂]
  unfold asm
  rw [← b1, ← b2]
  rfl

/-- The mean of one factor, for independent cells with prescribed raw moves. -/
theorem factor_le (F : P577.MainContents → ℝ≥0∞)
    (hF : ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F s ∂ref e r P ≤ ref e r P (coarse ⁻¹' {c}))
    (hF0 : ∀ s, ref e r P (coarse ⁻¹' {coarse s}) = 0 → F s = 0)
    (v : Fin W → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0) (o : Offs) :
    ∫⁻ x, ∫⁻ σ, F (asm e r (rd₁ e r h₁ h₂ x) (rd₂ e r h₂ x) o σ) ∂seamLaw e r P
      ∂(Measure.pi fun j => condCell (v j)) ≤ 1 := by
  have hp := fun j => cond_prob (hv j)
  obtain ⟨-, -, h3⟩ := factor_probs e r P
  let em : Fin (outerCut e r false - innerCut e r) ⊕ Fin (outerCut e r true - innerCut e r) → Fin W :=
    Sum.elim (fun k => ⟨_, idx₁ e r h₁ h₂ k⟩) (fun k => ⟨_, idx₂ e r h₂ k⟩)
  have he : Function.Injective em := by
    rintro (a | a) (b | b) hab <;> simp only [em, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hab
    · congr 1; ext; omega
    · have := a.isLt; omega
    · have := b.isLt; omega
    · congr 1; ext; omega
  let G : ((Fin (outerCut e r false - innerCut e r) → Cell) ×
      (Fin (outerCut e r true - innerCut e r) → Cell)) → ℝ≥0∞ :=
    fun z => ∫⁻ σ, F (asm e r z.1 z.2 o σ) ∂seamLaw e r P
  have hm := map_comp (fun j => condCell (v j)) em he
  have h5 := lintegral_map (μ := Measure.pi fun j => condCell (v j))
    (f := fun y : _ ⊕ _ → Cell => G (fun k => y (.inl k), fun k => y (.inr k)))
    (g := fun y k => y (em k)) (measurable_of_countable _) (measurable_of_countable _)
  rw [hm] at h5
  have h6 := (measurePreserving_sumPiEquivProdPi (fun k => condCell (v (em k)))).lintegral_comp
    (f := G) (measurable_of_countable _)
  refine (le_of_eq (h5.symm.trans (h6.trans ?_))).trans (ref_fiber e r P F hF hF0
    (fun k => v (em (.inl k))) (fun k => v (em (.inr k))) (fun k => hv _) (fun k => hv _) o)
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
end

/-- Positions of the retained cells of one level. -/
def InBlk (t k : ℕ) : Prop := (t - outerCut e r false ≤ k ∧ k < t - innerCut e r) ∨
  (t + innerCut e r ≤ k ∧ k < t + outerCut e r true)

def blk (W t : ℕ) : Finset (Fin W) := Finset.univ.filter fun k => InBlk e r t k

theorem asm_on {W t : ℕ} (h₁ : outerCut e r false ≤ t) (h₂ : t + outerCut e r true ≤ W)
    (F : P577.MainContents → ℝ≥0∞) (o : Offs) (σ : Seam) :
    On (blk e r W t) fun x => F (asm e r (rd₁ e r h₁ h₂ x) (rd₂ e r h₂ x) o σ) := by
  intro x y h
  have a1 : rd₁ e r h₁ h₂ x = rd₁ e r h₁ h₂ y := funext fun k => h ⟨_, idx₁ e r h₁ h₂ k⟩
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := k.isLt; simp only [InBlk]; omega⟩)
  have a2 : rd₂ e r h₂ x = rd₂ e r h₂ y := funext fun k => h ⟨_, idx₂ e r h₂ k⟩
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := k.isLt; simp only [InBlk]; omega⟩)
  simp only [a1, a2]

/-- All positions are read from the raw moves. -/
theorem raw_reads {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (h : raws T.steps = raws T'.steps) (t : ℕ) :
    labelOf e T t = labelOf e T' t ∧ apOf e r T t = apOf e r T' t ∧ offsOf e r T t = offsOf e r T' t ∧
      ∀ u H a, cornerOf T u H a = cornerOf T' u H a := by
  obtain ⟨a1, a2, a3, a4⟩ := reads_raw hp h
  have a5 := path_raw h
  have a6 : labelOf e T t = labelOf e T' t := by rw [labelOf, a3]; rfl
  refine ⟨a6, ?_, ?_, fun u H a => ?_⟩
  · simp only [apOf, a4, a6]
  · unfold offsOf; rw [a5]
  · unfold cornerOf; rw [a1, a2]

theorem good_seam {T : SegmentTrace} {t : ℕ} (h : Good e r P T t) (hk : e.kind = .positive)
    (hf : e.half.forward = false) (hD : 0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior) :
    ∃ x, T.steps[(apOf e r T t).step]? = some x ∧
      (rawOf x).2 = ((runsOf x).length : ℤ) - 2 ∧
      (contents e r P T t).2.2.2.1 =
        seamOf e P (cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x)) x ∧
      10 * seamFar e P + 1 ≤ cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x) ∧
      cornerOf T (apOf e r T t).step (labelOf e T t) (rawOf x) + 10 * seamFar e P + 2 ≤
        (runsOf x).length := by
  obtain ⟨x, h1, -, h3, -, h5, h6, h7⟩ := seam_facts e r P h hk hf hD
  refine ⟨x, h1, h5, ?_, h6, h7⟩
  have hseam : (contents e r P T t).2.2.2.1 = some
      (seamChunk (T.seam (apOf e r T t).step (labelOf e T t)).1
          ((T.seam (apOf e r T t).step (labelOf e T t)).2 - seamFar e P) (nS e P) (-(seamFar e P : ℤ)),
        seamChunk (T.seam (apOf e r T t).step (labelOf e T t)).1
          ((T.seam (apOf e r T t).step (labelOf e T t)).2 + seamNear e P) (nS e P) (seamNear e P)) := by
    simp only [contents, P577.mainContents, passageRecord, hk, ite_true]; rfl
  rw [hseam, h3]
  rfl

theorem no_seam {T : SegmentTrace} {t : ℕ} (hk : e.kind ≠ .positive) :
    (contents e r P T t).2.2.2.1 = none := by
  simp only [contents, P577.mainContents, passageRecord, hk, ite_false]

end CriticalFK.P1399
