import CriticalFK.P1948Plan
import CriticalFK.P70Flags
import CriticalFK.P1315Flags

/-! P2004: a path which leaves a disk of the map meets the rim, and a drawing which fits a covering code is near the true drawing. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2004
open I01 P1948

section Finite
variable {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1))

/-- Two names of one point, or the point lies on the rim, if one flag belongs to the disk and the other does not. -/
theorem chain {a b : ST1.Flag (ST4.size k) × ST1.Triangle} (h : Relation.EqvGen (ST1.FlagGluing (ST1.representative x.1.1).1.val) a b) :
    ST1.flagInclusion (ST1.representative x.1.1).1.val a.1 a.2 = ST1.flagInclusion (ST1.representative x.1.1).1.val b.1 b.2 ∧
      ((a.1 ∈ D.flags ↔ b.1 ∈ D.flags) ∨ ST1.flagInclusion (ST1.representative x.1.1).1.val a.1 a.2 ∈ rim x D) := by
  induction h with
  | rel a b h =>
    obtain ⟨i,hi,rfl⟩ := h
    have e := P368.side (ST1.representative x.1.1).1.val i a.1 a.2 hi
    refine ⟨e.symm,?_⟩
    by_cases h1 : a.1 ∈ D.flags <;> by_cases h2 : ST1.across (ST1.representative x.1.1).1.val i a.1 ∈ D.flags
    · exact .inl (iff_of_true h1 h2)
    · exact .inr ⟨a.1,h1,i,h2,a.2,hi,rfl⟩
    · refine .inr ⟨_,h2,i,?_,a.2,hi,e.symm⟩
      rwa [P70.across_involutive]
    · exact .inl (iff_of_false h1 h2)
  | refl a => exact ⟨rfl,.inl Iff.rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm,ih.2.imp Iff.symm fun h => ih.1 ▸ h⟩
  | trans a b c _ _ h1 h2 =>
    refine ⟨h1.1.trans h2.1,?_⟩
    rcases h1.2 with h3 | h3
    · exact h2.2.imp h3.trans fun h => h1.1 ▸ h
    · exact .inr h3

/-- The closed flags which do not belong to the disk. -/
def outer : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  ⋃ t ∈ D.flagsᶜ, range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)

theorem outer_closed : IsClosed (outer x D) := (toFinite _).isClosed_biUnion fun t _ => P1315.range_closed t

theorem inner_closed : IsClosed (inner x D) := (toFinite _).isClosed_biUnion fun t _ => P1315.range_closed t

theorem inner_or (p : ST1.FlagSphere (ST1.representative x.1.1).1.val) : p ∈ inner x D ∨ p ∈ outer x D := by
  obtain ⟨t,q,rfl⟩ := P1315.exists_flag p
  by_cases h : t ∈ D.flags
  · exact .inl (mem_biUnion h (mem_range_self q))
  · exact .inr (mem_biUnion h (mem_range_self q))

theorem rim_of {p : ST1.FlagSphere (ST1.representative x.1.1).1.val} (h1 : p ∈ inner x D) (h2 : p ∈ outer x D) : p ∈ rim x D := by
  obtain ⟨t,ht,q,rfl⟩ := mem_iUnion₂.1 h1
  obtain ⟨t',ht',q',e⟩ := mem_iUnion₂.1 h2
  have h : Relation.EqvGen (ST1.FlagGluing (ST1.representative x.1.1).1.val) (t,q) (t',q') := Quotient.exact e.symm
  rcases (chain x D h).2 with h3 | h3
  · exact absurd (h3.1 ht) ht'
  · exact h3

/-- **A path which leaves the disk and does not meet P joins its start to the rim.** -/
theorem toRim_of {P : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val)} (c : C(unitInterval,ST1.FlagSphere (ST1.representative x.1.1).1.val))
    (h0 : c 0 ∈ inner x D) {s₀ : unitInterval} (h1 : c s₀ ∉ inner x D) (hP : ∀ s, c s ∉ P) : ToRim x D P (c 0) := by
  have hcl : IsClosed (c ⁻¹' outer x D) := (outer_closed x D).preimage c.continuous
  obtain ⟨τ,hτ,hmin⟩ := hcl.isCompact.exists_isLeast ⟨s₀,(inner_or x D _).resolve_left h1⟩
  have hlt : ∀ s < τ, c s ∈ inner x D := fun s hs => (inner_or x D _).resolve_right fun h => absurd (hmin h) (not_le.2 hs)
  have hτi : c τ ∈ inner x D := by
    rcases eq_or_ne τ 0 with rfl | hne
    · exact h0
    have hpos : (0 : unitInterval) < τ := unitInterval.pos_iff_ne_zero.2 hne
    have hc : closure (Iio τ) ⊆ c ⁻¹' inner x D := closure_minimal hlt ((inner_closed x D).preimage c.continuous)
    rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0,hpos⟩)] at hc
    exact hc self_mem_Iic
  have hle : ∀ s ≤ τ, c s ∈ inner x D := fun s hs => hs.lt_or_eq.elim (hlt s) fun h => h ▸ hτi
  refine ⟨c τ,rim_of x D hτi hτ,⟨⟨⟨fun s => c (s*τ),by fun_prop⟩,by simp,by simp⟩,fun s => ⟨hle _ ?_,hP _⟩⟩⟩
  exact unitInterval.mul_le_right

/-- A path which meets neither P nor the outside joins its ends inside; otherwise both ends which lie in the disk are joined to the rim. -/
theorem split {P : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val)} (c : C(unitInterval,ST1.FlagSphere (ST1.representative x.1.1).1.val))
    (h0 : c 0 ∈ inner x D) (h1 : c 1 ∈ inner x D) (hP : ∀ s, c s ∉ P) :
    JoinedIn (inner x D \ P) (c 0) (c 1) ∨ (ToRim x D P (c 0) ∧ ToRim x D P (c 1)) := by
  by_cases h : ∀ s, c s ∈ inner x D
  · exact .inl ⟨⟨c,rfl,rfl⟩,fun s => ⟨h s,hP s⟩⟩
  · push Not at h
    obtain ⟨s₀,hs⟩ := h
    refine .inr ⟨toRim_of x D c h0 hs hP,?_⟩
    let c' : C(unitInterval,ST1.FlagSphere (ST1.representative x.1.1).1.val) := ⟨fun s => c (unitInterval.symm s),by fun_prop⟩
    have e : c' 0 = c 1 := by simp [c']
    have h2 := toRim_of x D (P := P) c' (e ▸ h1) (s₀ := unitInterval.symm s₀) (by simpa [c'] using hs) fun s => hP _
    rwa [e] at h2

/-- **A place which fits is near the true one.** -/
theorem near {c : FanCaller (ST1.representative x.1.1)} {C : Code} {ψ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere} {r : ℕ}
    (hP : Placed x c C ψ) (hC : Covers x c C) (hS : Sound C r) {p : ST1.FlagSphere (ST1.representative x.1.1).1.val} (hp : p ∈ inner x c.disk)
    {y : ST1.Sphere} (hy : Fits x c C p y) : dist (ψ p) y < P705.slack r := by
  obtain ⟨t,ht,hpt⟩ := mem_iUnion₂.1 hp
  obtain ⟨w,hw,hn⟩ := hC t ht
  have hstar : p ∈ star x c.disk (pieceCell x c w.1) := mem_iUnion₂.2 ⟨t,⟨ht,hn⟩,hpt⟩
  exact (hS w hw).2 _ (hP w hw (mem_image_of_mem _ hstar)) _ (hy w hw hstar)

end Finite

/-! ### Tests with two buffers -/

theorem region_near {c : RegionCode} {s s' : ℝ} (h : s + s ≤ s') {y z : ST1.Sphere} (hy : y ∈ region c s) (hz : dist z y < s) :
    z ∈ region c s' := by
  obtain ⟨v,hv,h1⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion₂.2 ⟨v,hv,?_⟩
  rw [Metric.mem_ball] at h1 ⊢
  linarith [dist_triangle z y (rationalCenter v)]

/-- A path near an accepted one is accepted at the coarser buffer. -/
theorem accepts_near {q r r' : ℕ} (h : P705.slack r + P705.slack r ≤ P705.slack r') {y z : ℝ → ST1.Sphere}
    (hz : ∀ s ∈ Icc (0:ℝ) 1, dist (z s) (y s) < P705.slack r) (hy : (tests q r).Accepts y) : (tests q r').Accepts z := by
  obtain ⟨v,h1,h2,h3,h4⟩ := hy
  refine ⟨v,h1,fun i => ⟨(h2 i).1,region_near h (h2 i).2 (hz _ (h2 i).1)⟩,?_,fun p hp => ?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact region_near h (h3 (mem_image_of_mem _ hs)) (hz s hs)
  · obtain ⟨t,ht,he⟩ := List.mem_filterMap.1 hp
    by_cases hc : t.1 < (testCode q).1.length ∧ t.2.1 < (testCode q).1.length
    · have he2 := Option.some.inj ((dite_eq_left hc).symm.trans he)
      subst he2
      have h5 := h4 (⟨t.1,hc.1⟩,⟨t.2.1,hc.2⟩,region t.2.2 (P705.slack r)) (List.mem_filterMap.2 ⟨t,ht,dite_eq_left hc⟩)
      refine ⟨h5.1,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨(h2 _).1.1.trans hs.1,hs.2.trans (h2 _).1.2⟩
      exact region_near h (h5.2 (mem_image_of_mem _ hs)) (hz s hs1)
    · simp [hc] at he

/-- The loop clauses of two buffers have the same numbers. -/
theorem loops_near {q r r' : ℕ} (h : P705.slack r + P705.slack r ≤ P705.slack r') {B : Set ST1.Sphere × Set ST1.Sphere}
    (hB : B ∈ (tests q r').loops) : ∃ (m : ℕ) (A : Set ST1.Sphere × Set ST1.Sphere), (tests q r).loops[m]? = some A ∧
      (∀ y ∈ A.1, ∀ z, dist z y < P705.slack r → z ∈ B.1) ∧ ∀ y ∈ A.2, ∀ z, dist z y < P705.slack r → z ∈ B.2 := by
  let f (t : (ℕ × ℕ × RegionCode) × ℕ × ℕ × RegionCode) : Option (RegionCode × RegionCode) :=
    if (testCode q).1.length ≤ t.1.1 ∧ t.1.1 = t.2.1 ∧ t.1.2.1 = 0 ∧ t.2.2.1 = 1 then some (t.1.2.2,t.2.2.2) else none
  have key (s : ℝ) : loopRegions (testCode q) s =
      (((testCode q).2.2 ×ˢ (testCode q).2.2).filterMap f).map fun p => (region p.1 s,region p.2 s) := by
    rw [List.map_filterMap]
    unfold loopRegions
    congr 1
    funext t
    simp only [f]
    split_ifs <;> rfl
  have hB' : B ∈ loopRegions (testCode q) (P705.slack r') := hB
  rw [key] at hB'
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hB'
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.1 hp
  refine ⟨m,(region p.1 (P705.slack r),region p.2 (P705.slack r)),?_,fun y hy z hz => region_near h hy hz,fun y hy z hz => region_near h hy hz⟩
  change (loopRegions (testCode q) (P705.slack r))[m]? = _
  rw [key, List.getElem?_map, hm]
  rfl

end CriticalFK.P2004
