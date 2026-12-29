import CriticalFK.P1181
import CriticalFK.P1183
import CriticalFK.P1184
import CriticalFK.P1098Final

/-! P1212, 2: a sphere intersection of positive mass is impossible (assembly of the pieces of
the plan of P1081), a record which reveals the field off a smaller event, and the Borel form
of the containment of two sides. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1212
open S10 P801 P1081

/-- **No crosscut on the sphere**: the success event of an intersection record is null. -/
theorem intersection_null (hF : S43.U6_1a) (hj : JointLocality) (D : SphereSample)
    (M : SphereIntersection D) : D.P M.G = 0 := by
  by_contra hn
  obtain ⟨D₁, M₁, hb, hQ, h1⟩ := P1183.Gap4_of D M (pos_iff_ne_zero.2 hn)
  obtain ⟨S, h2⟩ := P1184.Gap5_of D₁ M₁ hb hQ h1
  obtain ⟨D₂, N, h3⟩ := P1098.Gap3_of (D₁.asDisk hb) S h2
  obtain ⟨C⟩ := P1099.Gap4_of hF hj D₂ N
  exact (ne_of_gt h3) (P1020.sideProbe_null P802.Extremal_of D₂ N C)

section Record
variable {Ω F : Type} [MeasurableSpace F] [Zero F]

/-- The record `ℛ` together with the values of `X` off `N`. -/
@[instance_reducible] def more (ℛ : MeasurableSpace Ω) (N : Set Ω) (X : Ω → F) : MeasurableSpace Ω :=
  ℛ ⊔ MeasurableSpace.comap (fun ω => if ω ∈ N then 0 else X ω) inferInstance

/-- Inside `N` nothing is added. -/
theorem more_inside {ℛ : MeasurableSpace Ω} {N : Set Ω} {X : Ω → F} (hN : MeasurableSet[ℛ] N)
    {E : Set Ω} (hE : MeasurableSet[more ℛ N X] E) (hEN : E ⊆ N) : MeasurableSet[ℛ] E := by
  have hle : more ℛ N X ≤
      (MeasurableSpace.comap (Subtype.val : N → Ω) ℛ).map (Subtype.val : N → Ω) := by
    refine sup_le (fun S hS => ⟨S, hS, rfl⟩) ?_
    rintro _ ⟨S, -, rfl⟩
    by_cases h0 : (0 : F) ∈ S
    · refine ⟨univ, MeasurableSet.univ, ?_⟩
      ext ω
      simp [ω.2, h0]
    · refine ⟨∅, MeasurableSet.empty, ?_⟩
      ext ω
      simp [ω.2, h0]
  obtain ⟨S, hS, he⟩ := hle E hE
  have : E = S ∩ N := by
    ext ω
    constructor
    · intro h
      have h1 : (⟨ω, hEN h⟩ : N) ∈ (Subtype.val : N → Ω) ⁻¹' E := h
      rw [← he] at h1
      exact ⟨h1, hEN h⟩
    · rintro ⟨h, h2⟩
      have h1 : (⟨ω, h2⟩ : N) ∈ (Subtype.val : N → Ω) ⁻¹' S := h
      rw [he] at h1
      exact h1
  rw [this]
  exact hS.inter hN

end Record

/-- Containment of two sides, tested on the rational points. -/
def NotIn (s t : Side) : Set (S10.Wall × S10.Wall) :=
  ⋃ n, {p | pt (rationalPoint n) ∈ p.2.side t} ∩ {p | pt (rationalPoint n) ∈ p.1.side s.opp}

theorem measurableSet_notIn (s t : Side) : MeasurableSet (NotIn s t) :=
  MeasurableSet.iUnion fun _ =>
    (measurable_snd (P209.measurableSet_side _ t)).inter
      (measurable_fst (P209.measurableSet_side _ s.opp))

theorem notIn_iff {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) (s t : Side) :
    (W, V) ∈ NotIn s t ↔ ¬ V.side t ⊆ W.side s := by
  have hs := P209.sides hW s
  have ht := (P209.sides hV t).openA
  constructor
  · intro h hsub
    obtain ⟨n, h1, h2⟩ := mem_iUnion.1 h
    exact hs.disj.le_bot ⟨hsub h1, h2⟩
  · intro h
    have hne : (V.side t ∩ W.side s.opp).Nonempty := by
      by_contra hn
      apply h
      have hd : Disjoint (V.side t) (W.side s.opp) :=
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
      have hc := hd.closure_right ht
      intro x hx
      by_contra hxs
      refine hc.le_bot ⟨hx, ?_⟩
      by_cases hl : x ∈ W.loop.trace
      · rw [← (P209.sides hW s.opp).frontierA] at hl
        exact frontier_subset_closure hl
      · exact subset_closure ((hs.union ▸ hl : x ∈ W.side s ∪ W.side s.opp).resolve_left hxs)
    have ho : IsOpen (pt ⁻¹' (V.side t ∩ W.side s.opp)) :=
      (ht.inter (P209.sides hW s.opp).openA).preimage OnePoint.continuous_coe
    obtain ⟨z, hz⟩ : (pt ⁻¹' (V.side t ∩ W.side s.opp)).Nonempty := by
      obtain ⟨x, hx, ⟨z, rfl⟩⟩ := OnePoint.denseRange_coe.inter_open_nonempty _
        (ht.inter (P209.sides hW s.opp).openA) hne
      exact ⟨z, hx⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho z hz
    obtain ⟨n, hn⟩ := P201.rat_dense (z := z) hε
    exact mem_iUnion.2 ⟨n, hb hn⟩

end CriticalFK.P1212
