import CriticalFK.P2067Codes

/-! P2067, clocks: the pieces of partners are the same sets. For `reframe z a v` they are those of v seen through the similarity (`shape_reframe`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

section Route
variable {m : ℕ} {v v' : SurfaceInput} {a a' : S12.Address} {θ : ℝ≥0 ≃o ℝ≥0}

theorem span_same (R : SameRoute m v a v' a' θ) (s t : ℝ≥0) : span v' a' (θ s) (θ t) = span v a s t := by
  refine congrArg closure (Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_))
  · rintro i ⟨k,τ,h1,h2,h3⟩
    obtain ⟨τ,rfl⟩ := θ.surjective τ
    obtain ⟨j,j1,j2⟩ := R.kids' i k τ h1
    rw [j2]
    exact subset_biUnion_of_mem (u := fun i => core .marks v (kid a i)) (show j ∈ {i | ∃ k τ, BornAt v a i k τ ∧ s < τ ∧ τ < t} from ⟨k,τ,j1,θ.lt_iff_lt.1 h2,θ.lt_iff_lt.1 h3⟩)
  · rintro i ⟨k,τ,h1,h2,h3⟩
    obtain ⟨j,j1,j2,-⟩ := R.kids i k τ h1
    rw [← j2]
    exact subset_biUnion_of_mem (u := fun i => core .marks v' (kid a' i)) (show j ∈ {i | ∃ k τ, BornAt v' a' i k τ ∧ θ s < τ ∧ τ < θ t} from ⟨k,θ τ,j1,θ.lt_iff_lt.2 h2,θ.lt_iff_lt.2 h3⟩)

theorem tip_same (R : SameRoute m v a v' a' θ) (τ : ℝ≥0) : tip v' a' (θ τ) = tip v a τ := by
  unfold tip
  refine Subset.antisymm (subset_iInter₂ fun s hs => ?_) (subset_iInter₂ fun s hs => ?_)
  · rw [← span_same R s τ]
    exact biInter_subset_of_mem (show θ s ∈ {s | s < θ τ} from θ.lt_iff_lt.2 hs)
  · obtain ⟨s,rfl⟩ := θ.surjective s
    rw [span_same R s τ]
    exact biInter_subset_of_mem (show s ∈ {s | s < τ} from θ.lt_iff_lt.1 hs)

theorem alive_same (R : SameRoute m v a v' a' θ) {s : ℝ≥0} (h : Alive v a s) : Alive v' a' (θ s) := by
  obtain ⟨p,h1,h2⟩ := h
  obtain ⟨q,q',g1,g2,-,-,g3,-⟩ := R.nodes
  cases Option.some.inj (h1.symm.trans g1)
  exact ⟨q',g2,(g3 s).2 h2⟩

theorem rest_same (R : SameRoute m v a v' a' θ) {s : ℝ≥0} (h : Alive v a s) : rest .marks v' a' (θ s) = rest .marks v a s := by
  obtain ⟨p,h1,h2⟩ := h
  exact R.rest s fun q hq => by cases Option.some.inj (h1.symm.trans hq); exact h2

theorem unborn_same (R : SameRoute m v a v' a' θ) {s : ℝ≥0} (h : ∀ n l, ¬BornAt v a n l s) : ∀ n l, ¬BornAt v' a' n l (θ s) := fun n l hb => by
  obtain ⟨i,h1,-⟩ := R.kids' n l s hb
  exact h i l h1

end Route

section Frame
variable {z a : ℂ} (ha : a ≠ 0) {v : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)
include ha hd

theorem span_reframe (b : S12.Address) (s t : ℝ≥0) : span (reframe z a v) b s t = affineSphere z a ⁻¹' span v b s t := by
  unfold span
  simp only [P1991.core_reframe ha hd]
  rw [← P1991.move_coe ha]
  simp only [Homeomorph.preimage_closure, preimage_iUnion]
  rfl

theorem tip_reframe (b : S12.Address) (τ : ℝ≥0) : tip (reframe z a v) b τ = affineSphere z a ⁻¹' tip v b τ := by
  unfold tip
  simp only [span_reframe ha hd, preimage_iInter]

/-- The pieces of `reframe z a v`. -/
theorem shape_reframe {ρ ρ₀ : S12.Address → ℝ → ST1.Sphere} (hρ : ∀ d c, affineSphere z a (ρ₀ d c) = ρ d c) {q : MosaicRequests} {u : MosaicMarks} {i : ℕ} {b : S12.Address}
    {S : Set ST1.Sphere} {r : MosaicRequest} (h : Shape v ρ q u i b S r) : Shape (reframe z a v) ρ₀ q u i b (affineSphere z a ⁻¹' S) r := by
  have ring : ∀ d (I : Set ℝ), affineSphere z a ⁻¹' (ρ d '' I) = ρ₀ d '' I := fun d I => by
    have e : ρ d '' I = affineSphere z a '' (ρ₀ d '' I) := by rw [image_image]; exact image_congr fun c _ => (hρ d c).symm
    rw [e, ← P1991.move_coe ha]
    exact preimage_image_eq _ (P1991.move z a ha).injective
  cases r with
  | fresh A => rw [show S = ∅ from h]; exact preimage_empty
  | sweep A t t' => obtain ⟨s,s',h1,h2,h3,h4,rfl⟩ := h; exact ⟨s,s',h1,h2,h3,h4,(span_reframe ha hd b s s').symm⟩
  | terminal A t => obtain ⟨s,h1,h2,rfl⟩ := h; exact ⟨s,h1,h2,(P1991.rest_reframe ha hd b s).symm⟩
  | bridge A ε => obtain ⟨n,k,τ,h1,rfl⟩ := h; exact ⟨n,k,τ,h1,(tip_reframe ha hd b τ).symm⟩
  | face A ε => obtain ⟨n,k,τ,h1,rfl⟩ := h; exact ⟨n,k,τ,h1,ring _ _⟩
  | chunk A ε t t' => obtain ⟨n,k,τ,c,c',h1,h2,h3,h4,rfl⟩ := h; exact ⟨n,k,τ,c,c',h1,h2,h3,h4,ring _ _⟩
  | central t t' => obtain ⟨c,c',h1,h2,h3,rfl⟩ := h; exact ⟨c,c',h1,h2,h3,ring _ _⟩

end Frame

/-- The two rings run through the same arcs, up to the change h of the fractions. -/
structure RingMatch (γ γ' : ℝ → ST1.Sphere) (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  one : h 1 = 1
  mono : StrictMonoOn h (Icc 0 1)
  arcs : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, c < c' → γ' '' Icc (h c) (h c') = γ '' Icc c c'

end CriticalFK.P2067
