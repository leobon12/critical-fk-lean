import CriticalFK.P1070Defs
import CriticalFK.P1070Geometry
import CriticalFK.P202Loops

/-! Restriction of a local record to a smaller recorded event, uniqueness of
the wall with a given place, and measurability of the contact of two walls. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1070
open S10 P801 P209

/-- An event of the enlarged record, cut by the smaller event on which the
additional variable is constant, belongs to the original record. -/
theorem measurableSet_inter_of_sup {Ω F : Type*} [MeasurableSpace F] [Zero F]
    {m : MeasurableSpace Ω} {f : Ω → F} {G : Set Ω} (hG : MeasurableSet[m] G)
    (hf : ∀ ω ∈ G, f ω = 0) {E : Set Ω}
    (hE : MeasurableSet[m ⊔ MeasurableSpace.comap f inferInstance] E) :
    MeasurableSet[m] (E ∩ G) := by
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun E => MeasurableSet[m] (E ∩ G)
      measurableSet_empty := by simp
      measurableSet_compl := fun A hA => by
        have : Aᶜ ∩ G = G \ (A ∩ G) := by ext; simp; tauto
        rw [this]; exact hG.diff hA
      measurableSet_iUnion := fun A hA => by
        rw [iUnion_inter]; exact MeasurableSet.iUnion hA }
  have hle : m ⊔ MeasurableSpace.comap f inferInstance ≤ m' := by
    refine sup_le (fun A hA => MeasurableSet.inter hA hG) ?_
    rintro _ ⟨B, -, rfl⟩
    change MeasurableSet[m] (f ⁻¹' B ∩ G)
    by_cases h0 : (0 : F) ∈ B
    · have : f ⁻¹' B ∩ G = G :=
        inter_eq_right.2 fun ω hω => by rw [mem_preimage, hf ω hω]; exact h0
      rw [this]; exact hG
    · have : f ⁻¹' B ∩ G = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => h0 ?_
        rw [← hf ω hω.2]; exact hω.1
      rw [this]; exact @MeasurableSet.empty _ m
  exact hle _ hE

/-- The same local wall on a smaller recorded event. The field of the root
on the discarded event is added to the record. -/
def LocalWall.restrict {D : P1081.SphereSample} (M : LocalWall D) (G' : Set D.Ω)
    (hm : MeasurableSet[M.record] G') (hs : G' ⊆ M.G) : LocalWall D where
  record := M.record ⊔ MeasurableSpace.comap (fun ω => if ω ∈ G' then 0 else D.h ω) inferInstance
  G := G'
  other := M.other
  side := M.side
  e := M.e
  g := M.g
  v := M.v
  measurable_other := M.measurable_other.mono le_sup_left le_rfl
  measurable_e := M.measurable_e.mono le_sup_left le_rfl
  full := by
    have hG : MeasurableSet G' := M.full.le _ hm
    exact {
      le := sup_le M.full.le
        (measurable_iff_comap_le.1 (Measurable.ite hG measurable_const D.measurable_h))
      hm := D.measurable_h
      gm := M.full.gm.mono le_sup_left le_rfl
      om := M.full.om.mono le_sup_left le_rfl
      success := (le_sup_left : M.record ≤ _) _ hm
      sub := M.full.sub.mono fun ω h hω => h (hs hω)
      cond := by
        intro E hE hEG φ
        have h := measurableSet_inter_of_sup hm (fun ω hω => ite_eq_left hω) hE
        rw [inter_eq_left.2 hEG] at h
        exact M.full.cond E h (hEG.trans hs) φ }
  failure_record := (comap_measurable _).mono le_sup_right le_rfl
  valid := M.valid.mono fun ω h hω => h (hs hω)
  mean := M.mean.mono fun ω h hω => h (hs hω)

theorem CarriesTrace.restrict {D : P1081.SphereSample} {M : LocalWall D} {T : D.Ω → PlaneField}
    (h : CarriesTrace D M T) {G' : Set D.Ω} (hm : MeasurableSet[M.record] G') (hs : G' ⊆ M.G) :
    CarriesTrace D (M.restrict G' hm hs) T :=
  Eventually.mono h fun _ h hω => h (hs hω)

theorem MeanBetween.restrict {D : P1081.SphereSample} {M : LocalWall D}
    (h : MeanBetween D M) {G' : Set D.Ω} (hm : MeasurableSet[M.record] G') (hs : G' ⊆ M.G) :
    MeanBetween D (M.restrict G' hm hs) :=
  Eventually.mono h fun _ h hω => h (hs hω)

instance : Countable Place :=
  Function.Injective.countable (f := fun i : Place => (i.z, i.z', i.r, i.k)) (by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)

/-- Two disjoint loops with marked sides sharing a point and missing a point
have nested marked sides. -/
theorem nested_of_common {V X : S10.Wall} (hV : V.Valid) (hX : X.Valid) {u v : Side}
    (hd : Disjoint V.loop.trace X.loop.trace) {z b : Sph}
    (hzV : z ∈ V.side u) (hzX : z ∈ X.side v) (hbV : b ∉ V.side u) (hbX : b ∉ X.side v) :
    V.side u ⊆ X.side v ∨ X.side v ⊆ V.side u := by
  have a := sides hV u
  have c := sides hX v
  rcases c.side_of (P202.trace_connected hV).isPreconnected hd with h1 | h1
  · rcases a.side_of (P202.trace_connected hX).isPreconnected hd.symm with h2 | h2
    · exfalso
      have h3 : Disjoint (X.side v.opp) V.loop.trace :=
        disjoint_left.2 fun x hx ht => c.disj.le_bot ⟨h1 ht, hx⟩
      obtain ⟨t, ht⟩ := (P202.trace_connected hX).nonempty
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (c.clB ht) _ a.openA (h2 ht)
      have h4 : X.side v.opp ⊆ V.side u := by
        rcases a.side_of c.connB.isPreconnected h3 with h | h
        · exact h
        · exact (a.disj.le_bot ⟨hw, h hw'⟩).elim
      have hbT : b ∈ X.loop.trace := by
        by_contra hn
        rcases (c.union ▸ hn : b ∈ X.side v ∪ X.side v.opp) with h | h
        · exact hbX h
        · exact hbV (h4 h)
      exact hbV (h2 hbT)
    · left
      have h3 : Disjoint (V.side u) X.loop.trace :=
        disjoint_left.2 fun x hx ht => a.disj.le_bot ⟨hx, h2 ht⟩
      rcases c.side_of a.connA.isPreconnected h3 with h | h
      · exact h
      · exact (c.disj.le_bot ⟨hzX, h hzV⟩).elim
  · right
    have h3 : Disjoint (X.side v) V.loop.trace :=
      disjoint_left.2 fun x hx ht => c.disj.le_bot ⟨hx, h1 ht⟩
    rcases a.side_of c.connA.isPreconnected h3 with h | h
    · exact h
    · exact (a.disj.le_bot ⟨hzV, h hzX⟩).elim

/-- A place determines the wall. -/
theorem Picked.unique {q : Bool} {S : WallSystem} (hS : ValidSystem q S) {i : Place}
    {V X : S10.Wall} {u : Side} (hV : Picked i S V u) (hX : Picked i S X u) : V = X := by
  by_cases hl : V.loop = X.loop
  · obtain ⟨n, hn⟩ := hV.1
    obtain ⟨m, hm⟩ := hX.1
    obtain rfl := hS.2.1 n m V X hn hm hl
    exact Option.some_injective _ (hn.symm.trans hm)
  exfalso
  have hVv := (hS.1 V hV.1).1
  have hXv := (hS.1 X hX.1).1
  have hd := hS.2.2.2 V X hV.1 hX.1 hl
  have hb : rp i.z' ∈ i.ball := mem_ball_self (by positivity)
  have key : ∀ {A B : S10.Wall}, Picked i S A u → Picked i S B u →
      A.side u ⊆ B.side u → A.side u = B.side u := by
    intro A B hA hB hsub
    by_contra hne
    have hss : A.side u ⊂ B.side u := hsub.ssubset_of_ne hne
    have h1 : i.larger S (B.side u) ⊂ i.larger S (A.side u) := by
      refine ssubset_iff_of_subset ?_ |>.2 ⟨B.side u, ⟨B, u, hB.1, rfl, hss, hB.2.2.1⟩, ?_⟩
      · rintro C ⟨Y, v, hY, he, hs, h⟩
        exact ⟨Y, v, hY, he, hss.trans hs, h⟩
      · rintro ⟨-, -, -, -, hs, -⟩
        exact hs.ne rfl
    have h2 := ncard_lt_ncard h1 hA.2.2.2.1
    rw [hA.2.2.2.2, hB.2.2.2.2] at h2
    exact h2.ne rfl
  have he : V.side u = X.side u := by
    rcases nested_of_common hVv hXv hd hV.2.1 hX.2.1
        (fun h => hV.2.2.1.le_bot ⟨h, hb⟩) (fun h => hX.2.2.1.le_bot ⟨h, hb⟩) with h | h
    · exact key hV hX h
    · exact (key hX hV h).symm
  obtain ⟨t, ht⟩ := (P202.trace_connected hVv).nonempty
  refine hd.le_bot ⟨ht, ?_⟩
  rw [← (sides hXv u).frontierA, ← he, (sides hVv u).frontierA]
  exact ht

theorem measurableSet_contact {Y : Type*} [MeasurableSpace Y] {f g : Y → S10.Wall}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {y | ((f y).loop.trace ∩ (g y).loop.trace).Nonempty} := by
  have hc : ∀ (n k : ℕ), MeasurableSet
      {W : S10.Wall | infDist (rp n) W.loop.trace < 1 / ((k : ℝ) + 1)} := by
    intro n k
    have h : Continuous fun a : ST3.Loop => infDist (rp n) a.trace :=
      (TopologicalSpace.NonemptyCompacts.lipschitz_infDist_const (rp n)).continuous.comp
        P39.trace_lipschitz.continuous
    exact measurableSet_lt (h.measurable.comp measurable_loop) measurable_const
  have he : {y | ((f y).loop.trace ∩ (g y).loop.trace).Nonempty} =
      ⋂ k : ℕ, ⋃ n : ℕ,
        (f ⁻¹' {W | infDist (rp n) W.loop.trace < 1 / ((k : ℝ) + 1)}) ∩
        (g ⁻¹' {W | infDist (rp n) W.loop.trace < 1 / ((k : ℝ) + 1)}) := by
    ext y
    have hcf : IsCompact (f y).loop.trace := (P39.traceCompact (f y).loop).isCompact
    have hcg : IsCompact (g y).loop.trace := (P39.traceCompact (g y).loop).isCompact
    have hnf : (f y).loop.trace.Nonempty := (P39.traceCompact (f y).loop).nonempty
    have hng : (g y).loop.trace.Nonempty := (P39.traceCompact (g y).loop).nonempty
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, hx, hx'⟩ k
      obtain ⟨n, hn⟩ := exists_rp (isOpen_ball (x := x) (ε := 1 / ((k : ℝ) + 1)))
        ⟨x, mem_ball_self (by positivity)⟩
      exact ⟨n, (infDist_le_dist_of_mem hx).trans_lt hn, (infDist_le_dist_of_mem hx').trans_lt hn⟩
    · intro h
      by_contra hn
      have hd : Disjoint (f y).loop.trace (g y).loop.trace :=
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hn)
      obtain ⟨δ, hδ, h2⟩ := hd.exists_thickenings hcf hcg.isClosed
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      obtain ⟨n, h3, h4⟩ := h k
      exact h2.le_bot ⟨(mem_thickening_iff_infDist_lt hnf).2 (h3.trans hk),
        (mem_thickening_iff_infDist_lt hng).2 (h4.trans hk)⟩
  rw [he]
  exact .iInter fun k => .iUnion fun n => (hf (hc n k)).inter (hg (hc n k))

end CriticalFK.P1070
