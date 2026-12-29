import CriticalFK.P2113Rigid
import CriticalFK.P1645Final

/-! P2113: almost every sample of a surface with almost all marks is good (`Pt`): `pt_ae`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P2111

section kids
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- The jump requests of an admissible chart are births of fixed children in the tree. -/
theorem kid_of (O : Ok x z.1) (hA : eventuallyAdmissible x.primary z.1 h z.2) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) :
    ∃ f ε a k, jumpOf r = some (f, ε) ∧ P873.Follows x.primary z.1 r.address a ∧ Kid x z.1 (pick x z.1 r.address f ε (z.2.2[i]?.getD 0)) a k ∧
      ∃ s τ, P598.BornAt (surfaceInput x z.1) a k s τ := by
  obtain ⟨f, ε, hf⟩ := jump_of hj
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j z.1) r.address = some c := by
    filter_upwards [hA] with j hA
    obtain ⟨w, e, ⟨h1, -⟩, -⟩ := jump_data (S := (run x.primary z h).stage j) hA hr hj
    exact (Option.bind_eq_some_iff.1 h1).imp fun c hc => hc.1
  obtain ⟨a, ha, -⟩ := P2066.names O.fit _ hc
  have hp : ∀ᶠ j in atTop, (pick x z.1 r.address f ε (z.2.2[i]?.getD 0) j).isSome = true := by
    filter_upwards [hA] with j hA
    obtain ⟨w, e, -, h2, -⟩ := jump_data (S := (run x.primary z h).stage j) hA hr hj
    have h3 := event_at (X := x.primary.finite j z.1) (P := x.primary.scale j) (m := z.2) hr hf
    have h2 : ((finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) h z.2)[i]?).bind (·.events.head?) = some e := h2
    rw [h3] at h2
    obtain ⟨q, h4, -⟩ := Option.map_eq_some_iff.1 h2
    unfold pick; rw [h4]; rfl
  have hε : 0 < ε := P1311.Legal.positive (hA.mono fun _ hj => hj.2.1) r (List.mem_of_getElem? hr) r.address ε (by
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf <;> obtain ⟨-, rfl⟩ := hf
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_, _, rfl⟩))
  obtain ⟨k, hK, τ, ⟨s, c, t1, -⟩, -⟩ := kid_select O ha hp hε
  exact ⟨f, ε, a, k, hf, ha, hK, s, τ, t1⟩

theorem sides_of (O : Ok x z.1) (hA : eventuallyAdmissible x.primary z.1 h z.2) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) :
    ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ e, evt ((run x.primary z h).stage j) i = some e → e.step.side = s := by
  obtain ⟨f, ε, a, k, hf, -, hK, s, τ, hb⟩ := kid_of O hA hr hj
  refine ⟨if s = 0 then .left else .right, ?_⟩
  filter_upwards [side_ev O hK hb] with j h1 e he
  have h3 := event_at (X := x.primary.finite j z.1) (P := x.primary.scale j) (m := z.2) hr hf
  have he : (mosaicJump (x.primary.finite j z.1) r.address (x.primary.scale j) ε f (z.2.2[i]?.getD 0)).map (·.2) = some e := h3.symm.trans he
  obtain ⟨q, h4, rfl⟩ := Option.map_eq_some_iff.1 he
  unfold pick at h1; rw [h4] at h1
  exact Option.some.inj h1

theorem kids_of (O : Ok x z.1) (hA : eventuallyAdmissible x.primary z.1 h z.2) {i : ℕ} {r : MosaicRequest} {n : S12.Address} (hr : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (hn : Here x.primary z.1 n) :
    (∀ᶠ j in atTop, (∃ w e, P965.BornAt (x.primary.finite j z.1) (x.primary.scale j) h z.2 r.address n i w e) ∧ P866.Born ((run x.primary z h).stage j).code (x.primary.finite j z.1) (x.primary.scale j) z.2 i n) ∨
      ∀ᶠ j in atTop, (¬ ∃ w e, P965.BornAt (x.primary.finite j z.1) (x.primary.scale j) h z.2 r.address n i w e) ∧ ¬ P866.Born ((run x.primary z h).stage j).code (x.primary.finite j z.1) (x.primary.scale j) z.2 i n := by
  obtain ⟨f, ε, a, k, hf, ha, hK, -⟩ := kid_of O hA hr hj
  obtain ⟨b, hb, -⟩ := P2066.names O.fit _ hn
  have B : ∀ᶠ j in atTop, (P866.Born ((run x.primary z h).stage j).code (x.primary.finite j z.1) (x.primary.scale j) z.2 i n ↔ b = P873.child a k) := by
    filter_upwards [born_ev O hK hb] with j h1
    have h3 := event_at (X := x.primary.finite j z.1) (P := x.primary.scale j) (m := z.2) hr hf
    have h3 : P866.jumpEvent ((run x.primary z h).stage j).code (x.primary.finite j z.1) (x.primary.scale j) z.2 i = (pick x z.1 r.address f ε (z.2.2[i]?.getD 0) j).map (·.2) := h3
    unfold P866.Born
    rw [h3]; exact h1
  -- a birth is a birth
  have C : ∀ᶠ j in atTop, (∃ w e, P965.BornAt (x.primary.finite j z.1) (x.primary.scale j) h z.2 r.address n i w e) → P866.Born ((run x.primary z h).stage j).code (x.primary.finite j z.1) (x.primary.scale j) z.2 i n := by
    filter_upwards [hA] with j hA ⟨w, e, h1, c, _, h2⟩
    obtain ⟨w', e', h3, h4, -⟩ := jump_data (S := (run x.primary z h).stage j) hA hr hj
    obtain ⟨-, rfl⟩ := jump_unique h1 h3
    exact ⟨e, _, h4, h2, by rw [P505.detachedCaller_disk]⟩
  by_cases hk : b = P873.child a k
  · subst hk
    obtain ⟨I, τ, -, -, -, hI⟩ := hK
    refine .inl ?_
    filter_upwards [B, hI, ha, hb, hA] with j b1 ⟨e, c, c1, c2, c3, c4⟩ a1 a2 hA
    refine ⟨?_, b1.2 rfl⟩
    obtain ⟨w', e', h3, h4, -⟩ := jump_data (S := (run x.primary z h).stage j) hA hr hj
    have h5 := event_at (X := x.primary.finite j z.1) (P := x.primary.scale j) (m := z.2) hr hf
    have h5 : some e' = (pick x z.1 r.address f ε (z.2.2[i]?.getD 0) j).map (·.2) := h4.symm.trans h5
    rw [c1] at h5
    cases Option.some.inj h5
    exact ⟨w', _, h3, c, a1.trans c3, a2.trans c4⟩
  · exact .inr (by filter_upwards [B, C] with j b1 c1 using ⟨fun h => hk (b1.1 (c1 h)), fun h => hk (b1.1 h)⟩)
end kids

/-- **Almost every point is good.** -/
theorem pt_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hC : S02.T1_1) (h9 : S08.P5_9) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (h : ℕ) :
    ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, eventuallyAdmissible x.primary z.1 h z.2 → Pt x.primary z h := by
  obtain ⟨hp, hm⟩ := P1821.parts hx
  have X : P964.Ext x.primary := by
    rcases id hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, SliceBalance x.primary z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  have hO : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, Ok x z.1 := Measure.quasiMeasurePreserving_fst.ae (ok_ae hT hF hC h9 hx)
  have hL := P1674.Gap1_of hT hF
  have hE := equal_of hT hF hL
  have hP := P1677.Gap4_of P1676.Gap3_of P1675.Gap2_of
  have hK := P1679.Gap6_of hT hF P1678.Gap5_of
  have t0 := P1680.Gap7_of hT hF hL hE hP hK P1675.Gap2_of
  filter_upwards [P1680.site_ae hT hF hL hE hP hK P1675.Gap2_of hp hm h, P1644.set3_ae hT hF hp hm, hb, t0 Ω x.primary hp hm h, P1681.generic_ae x.primary X.finite h, hO] with z a1 a2 a3 a4 a5 O hA
  exact ⟨a1 hA, a2, ⟨a2.ready, a3, hA, a4 hA, a5⟩, sides_of O hA, kids_of O hA⟩

end CriticalFK.P2113
#print axioms CriticalFK.P2113.pt_ae
