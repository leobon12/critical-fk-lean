import CriticalFK.P2032Names
import CriticalFK.P2082Start

/-! P2031, part 1 (deterministic): one address b among the first m of the link (`FirstAt`). Node of b up to its area; all children of b have the same cell and rim. So births, trunks and passages of b correspond, with the
clock divided by t (`born_first`, `trunk_first`, `span_first`); a sweep of b with the same set has the same times (`sweep_first`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2031
open S15 I01 P701 P598 P1996 P1899
open P2032 (Same)

/-- The address b and its children in v and in v'. -/
structure FirstAt (t : ℝ) (z a : ℂ) (v v' : SurfaceInput) (b : S12.Address) : Prop where
  node : ∃ p p', nodeAt v b = some p ∧ nodeAt v' b = some p' ∧ noArea p' = noArea (convertNode t p)
  cell : core .marks v' b = affineSphere z a ⁻¹' core .marks v b
  kid : ∀ j, core .marks v' (kid b j) = affineSphere z a ⁻¹' core .marks v (kid b j) ∧ ∃ p p', nodeAt v (kid b j) = some p ∧ nodeAt v' (kid b j) = some p' ∧ RimAlike t p p'

variable {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {b : S12.Address}

theorem born_congr {v v' : SurfaceInput} {a : S12.Address} {q p c c' : S12.PrimaryNode} (hq : nodeAt v a = some q) (hp : nodeAt v' a = some p) (h : noArea p = noArea q) {i : ℕ}
    (hc : nodeAt v (P598.kid a i) = some c) (hc' : nodeAt v' (P598.kid a i) = some c') (h1 : c'.2.1 = c.2.1) (h2 : perimOf c' = perimOf c) {k : Fin 2} {τ : ℝ≥0} : BornAt v' a i k τ ↔ BornAt v a i k τ := by
  have e1 : sideOf p = sideOf q := show sideOf (noArea p) = sideOf (noArea q) by rw [h]
  have e2 : lifeOf p = lifeOf q := show lifeOf (noArea p) = lifeOf (noArea q) by rw [h]
  constructor
  · rintro ⟨p0, c0, g1, g2, g3, g4, g5, g6⟩
    rw [hp] at g1; cases g1
    rw [hc'] at g2; cases g2
    exact ⟨q, c, hq, hc, h2 ▸ g3, g4, e2 ▸ g5, by rw [← e1, ← h1, ← h2]; exact g6⟩
  · rintro ⟨p0, c0, g1, g2, g3, g4, g5, g6⟩
    rw [hq] at g1; cases g1
    rw [hc] at g2; cases g2
    exact ⟨p, c', hp, hc', h2.symm ▸ g3, g4, e2.symm ▸ g5, by rw [e1, h1, h2]; exact g6⟩

theorem rim_perim {p p' : S12.PrimaryNode} (h : RimAlike t p p') : perimOf p' = t⁻¹ * perimOf p := by
  obtain ⟨-, -, -, h, -⟩ := h
  unfold perimOf
  rw [h, h]; ring

/-- **Births of b.** -/
theorem born_first (ht : 0 < t) (H : FirstAt t z a v v' b) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : BornAt v' b i k τ ↔ BornAt v b i k (t.toNNReal * τ) := by
  obtain ⟨p, p', h1, h2, h3⟩ := H.node
  obtain ⟨-, c, c', h4, h5, h6⟩ := H.kid i
  rw [← born_unit ht]
  refine born_congr (v := P1622.inUnit t v) (q := convertNode t p) (c := convertNode t c) (by rw [node_unit, h1]; rfl) h2 h3 (by rw [node_unit, h4]; rfl) h5 (show (signOf c').1 = (signOf c).1 by rw [h6.2.1]) ?_
  rw [rim_perim h6, perim_unit ht]

/-- **Trunks of b.** -/
theorem trunk_first (ht : 0 < t) (ha : a ≠ 0) (H : FirstAt t z a v v' b) (s u : ℝ≥0) :
    trunk .marks v' b s u = P1991.move z a ha ⁻¹' trunk .marks v b (t.toNNReal * s) (t.toNNReal * u) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key : ∀ ε : ℝ, {i | ∃ k τ c, BornAt v' b i k τ ∧ s < τ ∧ τ < u ∧ nodeAt v' (P598.kid b i) = some c ∧ perimOf c < ε} =
      {i | ∃ k τ c, BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * u ∧ nodeAt v (P598.kid b i) = some c ∧ perimOf c < t * ε} := fun ε => by
    ext i
    obtain ⟨-, c, c', h4, h5, h6⟩ := H.kid i
    have e := rim_perim h6
    constructor
    · rintro ⟨k, τ, c₀, g1, g2, g3, g4, g5⟩
      rw [h5] at g4; cases g4
      rw [e, inv_mul_lt_iff₀ ht] at g5
      exact ⟨k, _, c, (born_first ht H _ _ _).1 g1, mul_lt_mul_of_pos_left g2 hT, mul_lt_mul_of_pos_left g3 hT, h4, g5⟩
    · rintro ⟨k, τ, c₀, g1, g2, g3, g4, g5⟩
      rw [h4] at g4; cases g4
      rw [← time_back ht τ] at g1 g2 g3
      exact ⟨k, _, c', (born_first ht H _ _ _).2 g1, lt_of_mul_lt_mul_left g2 hT.le, lt_of_mul_lt_mul_left g3 hT.le, h5, by rw [e, inv_mul_lt_iff₀ ht]; exact g5⟩
  have cells : ∀ S : Set ℕ, closure (⋃ i ∈ S, core .marks v' (P598.kid b i)) = P1991.move z a ha ⁻¹' closure (⋃ i ∈ S, core .marks v (P598.kid b i)) := fun S => by
    rw [Homeomorph.preimage_closure, preimage_iUnion₂]
    exact congrArg closure (iUnion₂_congr fun i _ => by rw [P1991.move_coe ha]; exact (H.kid i).1)
  unfold trunk
  simp only [key, cells, preimage_iInter]
  refine Subset.antisymm (subset_iInter₂ fun ε hε => ?_) (subset_iInter₂ fun ε hε => ?_)
  · refine (iInter₂_subset (t⁻¹ * ε) (mul_pos (inv_pos.2 ht) hε)).trans ?_
    rw [mul_inv_cancel_left₀ ht.ne']
  · exact iInter₂_subset (t * ε) (mul_pos ht hε)

/-- **Passages of b.** -/
theorem span_first (ht : 0 < t) (ha : a ≠ 0) (H : FirstAt t z a v v' b) (s u : ℝ≥0) :
    P1996.span v' b s u = affineSphere z a ⁻¹' P1996.span v b (t.toNNReal * s) (t.toNNReal * u) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have e : {i | ∃ k τ, BornAt v' b i k τ ∧ s < τ ∧ τ < u} = {i | ∃ k τ, BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * u} := by
    ext i
    constructor
    · rintro ⟨k, τ, h1, h2, h3⟩
      exact ⟨k, _, (born_first ht H _ _ _).1 h1, mul_lt_mul_of_pos_left h2 hT, mul_lt_mul_of_pos_left h3 hT⟩
    · rintro ⟨k, τ, h1, h2, h3⟩
      rw [← time_back ht τ] at h1 h2 h3
      exact ⟨k, _, (born_first ht H _ _ _).2 h1, lt_of_mul_lt_mul_left h2 hT.le, lt_of_mul_lt_mul_left h3 hT.le⟩
  unfold P1996.span
  rw [e, ← P1991.move_coe ha, Homeomorph.preimage_closure, preimage_iUnion₂]
  exact congrArg closure (iUnion₂_congr fun i _ => by rw [P1991.move_coe ha]; exact (H.kid i).1)

theorem cut_down (ht : 0 < t) (l : Spot) (u : ℚ) : t.toNNReal * cutTime (down t l).2.1 (down t l).2.2 u = cutTime l.2.1 l.2.2 u := by
  show t.toNNReal * (t.toNNReal⁻¹ * l.2.1 + Real.toNNReal u * (t.toNNReal⁻¹ * l.2.2 - t.toNNReal⁻¹ * l.2.1)) = l.2.1 + Real.toNNReal u * (l.2.2 - l.2.1)
  rw [← mul_tsub, mul_add, time_back ht, mul_left_comm, time_back ht]

/-- One child below which everything is the same. -/
theorem twin_same (ht : 0 < t) {d : S12.Address} (h : Same t z a v v' d) {p} (hp : nodeAt v d = some p) : Twin (affineSphere z a) t⁻¹ v d v' d := by
  refine ⟨fun e => (h e).1, p, convertNode t p, hp, ?_, perim_unit ht p⟩
  have := (h []).2
  rwa [below_nil, hp] at this

/-- The children of a caller which exist in v' at the same addresses. -/
theorem twins_same (ht : 0 < t) {A A' : Set S12.Address} (e : A' = A) (hS : ∀ d ∈ A, Same t z a v v' d) (hn : ∀ d ∈ A, ∃ p, nodeAt v d = some p) :
    Twins (affineSphere z a) t⁻¹ v A v' A' := by
  subst e
  exact ⟨fun d hd => ⟨d, hd, twin_same ht (hS d hd) (hn d hd).choose_spec⟩, fun d hd => ⟨d, hd, twin_same ht (hS d hd) (hn d hd).choose_spec⟩⟩

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'} (O : P2111.Ok x ω) (O' : P2111.Ok y ω')
  (ht : 0 < t) (ha : a ≠ 0)
include O' ha

/-- `P2032.kids_same`, from the cells of the children. -/
theorem kids_cells {b b' : S12.Address} {T T' : Set ℕ} (hT : T.Nontrivial) (hT' : T'.Nontrivial)
    (hS : ∀ i ∈ T, core .marks (surfaceInput y ω') (P598.kid b i) = affineSphere z a ⁻¹' core .marks (surfaceInput x ω) (P598.kid b i))
    (h : closure (⋃ i ∈ T', core .marks (surfaceInput y ω') (P598.kid b' i)) = affineSphere z a ⁻¹' closure (⋃ i ∈ T, core .marks (surfaceInput x ω) (P598.kid b i))) : b = b' ∧ T = T' := by
  refine P2032.kids_inj O' hT hT' ?_
  rw [h, ← P1991.move_coe ha, Homeomorph.preimage_closure, preimage_iUnion₂]
  exact congrArg closure (iUnion₂_congr fun i hi => by rw [P1991.move_coe ha]; exact hS i hi)

include O ht in
/-- **A sweep of b with the same set has the same times.** -/
theorem sweep_first {l l' : Spot} (H : FirstAt t z a (surfaceInput x ω) (surfaceInput y ω') l.1) (hl : IsSpan (surfaceInput x ω) l) (hl' : IsSpan (surfaceInput y ω') l')
    (h : P1996.span (surfaceInput y ω') l'.1 l'.2.1 l'.2.2 = affineSphere z a ⁻¹' P1996.span (surfaceInput x ω) l.1 l.2.1 l.2.2) : l' = down t l := by
  obtain ⟨e1, e2⟩ := kids_cells O' ha (P2032.span_many O hl) (P2032.span_many O' hl') (fun i _ => (H.kid i).1) h
  refine (P2080.unique_of O').span _ _ hl' ?_ ?_
  · obtain ⟨p, p', h1, h2, h3⟩ := H.node
    obtain ⟨q, g1, g2, g3⟩ := hl
    rw [h1] at g1; cases g1
    refine ⟨p', h2, mul_lt_mul_of_pos_left g2 (inv_pos.2 (Real.toNNReal_pos.2 ht)), ?_⟩
    rw [show lifeOf p' = lifeOf (convertNode t p) from show lifeOf (noArea p') = lifeOf (noArea (convertNode t p)) by rw [h3], life_unit ht]
    exact (time_back ht _).symm ▸ g3
  · rw [h, span_first (b := (down t l).1) ht ha H]
    show _ = _ ⁻¹' P1996.span _ l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) (t.toNNReal * (t.toNNReal⁻¹ * l.2.2))
    rw [time_back ht, time_back ht]
end Two

end CriticalFK.P2031
