import CriticalFK.P2150Walk
import CriticalFK.P2067Transfer

/-! P2150, part 4: names for the callers of a tiling. Every caller gets one cutoff κ (in units of the blue perimeter) for the letters of its children and one cutoff E (a length) for its jumps; both are smaller than the finitely many children behind
which something is cut. `Naming` is all that the list of requests uses. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open P1548
open P598 (BornAt nodeAt lifeOf perimOf below' kid)
open P2067 (TreeFine recode unitOf name_snoc Letter Step)
open P1995 (TreeName Picks)

variable {v : I01.SurfaceInput} {Λ : List Part} {a b : S12.Address}

structure Naming (v : I01.SurfaceInput) (Λ : List Part) (N : S12.Address → S12.Address) (κ E : S12.Address → ℚ) (R : S12.Address → ℕ → ℕ) : Prop where
  name : ∀ a, Vis Λ a → TreeName v (N a) a
  take : ∀ a n, (N a).take n = N (a.take n)
  length : ∀ a, (N a).length = a.length
  zero : ∀ a, N (0 :: a) = 0 :: (N (0 :: a)).tail
  succ : ∀ i a, ∃ k l, N ((i + 1) :: a) = (k + 1) :: l
  kpos : ∀ a, 0 < κ a
  epos : ∀ a, 0 < E a
  letter : ∀ a i, CutAt Λ a i → ∃ f ρ, N (kid a i) = P873.child (N a) (P865.kid f (κ a) ρ)
  picks : ∀ a i c, CutAt Λ a i → nodeAt v (kid a i) = some c → Picks v a c.2.1 (E a) (R a i) i

theorem cutAt_finite (Λ : List Part) (a : S12.Address) : {i | CutAt Λ a i}.Finite := by
  refine ((List.finite_toSet Λ).biUnion (t := fun P => {i | P = .bridge a i ∨ ∃ e f, P = .slice a i e f}) fun P _ => Set.Subsingleton.finite ?_).subset fun i ⟨P,hP,h⟩ => mem_biUnion hP h
  rintro i h i' h'
  rcases h with rfl | ⟨e,f,rfl⟩ <;> rcases h' with h | ⟨e',f',h⟩ <;> cases h <;> rfl

/-- One small cutoff for all cut jumps of a caller. -/
theorem small_cut (F : Base v) (hb : ∀ a i, CutAt Λ a i → ∃ k τ, BornAt v a i k τ) (a : S12.Address) {t : ℝ} (ht : 0 < t) :
    ∃ κ : ℚ, 0 < κ ∧ ∀ i, ∃ rank, ∀ c, CutAt Λ a i → nodeAt v (kid a i) = some c → Picks v a c.2.1 (κ * t) rank i := by
  have one : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ c, CutAt Λ a i → nodeAt v (kid a i) = some c → m ≤ perimOf c := by
    intro i
    obtain ⟨p,h1,-,h2⟩ := F.tree.live (kid a i)
    exact ⟨_,h2,fun c _ h => by cases Option.some.inj (h1.symm.trans h); exact le_rfl⟩
  choose m m1 m2 using one
  obtain ⟨m₀,h1,h2⟩ : ∃ m₀ > 0, ∀ i ∈ {i | CutAt Λ a i}, m₀ ≤ m i := by
    rcases {i | CutAt Λ a i}.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1,one_pos,fun i hi => by rw [h0] at hi; exact hi.elim⟩
    · obtain ⟨i,-,hi⟩ := Set.exists_min_image _ m (cutAt_finite Λ a) h0
      exact ⟨m i,m1 i,hi⟩
  obtain ⟨κ,k1,k2⟩ := exists_rat_btwn (div_pos h1 ht)
  refine ⟨κ,by exact_mod_cast k1,fun i => ?_⟩
  by_cases hi : CutAt Λ a i
  · obtain ⟨k,τ,hB⟩ := hb a i hi
    obtain ⟨p,c,-,h4,-⟩ := id hB
    obtain ⟨rank,h⟩ := P2067.pick_exists F.tree (mul_pos k1 ht) hB h4 (((lt_div_iff₀ ht).1 k2).trans_le ((h2 i hi).trans (m2 i c hi h4)))
    exact ⟨rank,fun c' _ h' => by cases Option.some.inj (h4.symm.trans h'); exact h⟩
  · exact ⟨0,fun c h => absurd h hi⟩

theorem vis_kid {i : ℕ} (h : Vis Λ (kid a i)) : Vis Λ a := by
  obtain ⟨P,hP,c,h⟩ := h
  refine ⟨P,hP,i :: c,h.trans (congrArg some ?_)⟩
  rw [below_eq (kid_nil a i)]
  by_cases ha : a = []
  · subst ha; rfl
  · rw [below_eq ha, show kid a i = a ++ [i] from below_eq ha _, List.append_assoc]; rfl

theorem naming (F : Base v) (H : Whole v Λ) : ∃ N κ E R, Naming v Λ N κ E R := by
  have hb : ∀ a i, CutAt Λ a i → ∃ k τ, BornAt v a i k τ := fun a i h => by
    obtain ⟨P,hP,rfl | ⟨e,f,rfl⟩⟩ := h
    · obtain ⟨k,τ,c,h1,-⟩ := H.proper _ hP; exact ⟨k,τ,h1⟩
    · obtain ⟨⟨k,τ,c,h1,-⟩,-⟩ := H.proper _ hP; exact ⟨k,τ,h1⟩
  have hu := F.tree.unit
  choose κ k1 r k2 using fun a => small_cut F hb a hu
  choose E e1 R e2 using fun a => small_cut F hb a one_pos
  let let₀ : S12.Address → ℕ → ℕ := fun a i => P865.kid (((nodeAt v (kid a i)).map fun c => c.2.1).getD false) (κ a) (r a i)
  let ℓ : S12.Address → ℕ → ℕ := fun a i => if a = [] then (match i with | 0 => 0 | i + 1 => let₀ [] i + 1) else let₀ a i
  have hl : ∀ {a : S12.Address} (i : ℕ), a ≠ [] → ℓ a i = let₀ a i := fun {a} i h => by simp only [ℓ, h, ite_false]
  have nil : ∀ a, recode ℓ [] a = [] ↔ a = [] := fun a => by rw [← List.length_eq_zero_iff, P2067.recode_length, List.length_eq_zero_iff]
  have hs : ∀ a i, CutAt Λ a i → Step v a (let₀ a i) (kid a i) := by
    intro a i h
    obtain ⟨p,h1,-⟩ := F.tree.live (kid a i)
    refine ⟨p.2.1,κ a,r a i,i,?_,k1 a,k2 a i p h h1,rfl⟩
    simp only [let₀, h1, Option.map_some, Option.getD_some, P865.kid, Encodable.encodek]
  refine ⟨recode ℓ [],κ,E,R,⟨fun a => ?_,fun a n => P2067.recode_take a [] n,fun a => P2067.recode_length a [],fun a => rfl,fun i a => ⟨let₀ [] i,_,rfl⟩,k1,e1,fun a i h => ?_,fun a i c h h1 => by
    have := e2 a i c h h1; rwa [mul_one] at this⟩⟩
  · induction a using List.reverseRecOn with
    | nil => intro _; exact rfl
    | append_singleton a i ih =>
      intro hv
      rw [P2067.recode_append, List.nil_append]
      by_cases ha : a = []
      · subst ha
        refine name_snoc.2 ⟨[],rfl,?_⟩
        cases i with
        | zero => exact rfl
        | succ i => exact hs [] i (H.jumps [] i (.inr hv))
      · have e : a ++ [i] = kid a i := (below_eq ha _).symm
        rw [e] at hv ⊢
        refine name_snoc.2 ⟨a,ih (vis_kid hv),?_⟩
        unfold Letter
        rw [ite_eq_right (mt (nil a).1 ha), hl i ha]
        exact hs a i (H.jumps a i (.inr hv))
  · refine ⟨_,_,(?_ : _ = P873.child _ (let₀ a i))⟩
    by_cases ha : a = []
    · subst ha; rfl
    · rw [show kid a i = a ++ [i] from below_eq ha _, P2067.recode_append, List.nil_append, hl i ha, P873.child, ite_eq_right (mt (nil a).1 ha)]

/-- One name, one caller. -/
theorem Naming.inj {N κ E R} (F : Base v) (h : Naming v Λ N κ E R) (ha : Vis Λ a) (hb : Vis Λ b) (e : N a = N b) : a = b :=
  P2067.name_unique F.tree _ (h.name a ha) (e ▸ h.name b hb)

end CriticalFK.P2150
