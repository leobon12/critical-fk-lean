import CriticalFK.P1629Core
import CriticalFK.P1629Path
import CriticalFK.P1629Form

/-! P1799: the paths of the tree (`P1629.Gap3`), at one sample. A `Way` is a sequence of bridge children below one arc; every late disk of it `Catches`
the slice behind the arc: many inner slots of the slice are on its rim, and it is close to a point of the slice. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1799
open I01 P873 P865 P1629
open P872 (Cut InteriorSeeds ringBlock)

section defs
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)

/-- A sequence of bridge children from the disk `a` on, with a depth which has to be reached. -/
structure Way (a : S12.Address) (q : (ℕ → S12.Address) × ℕ) : Prop where
  zero : q.1 0 = a
  present : ∀ k, Present p ω (q.1 k)
  step : ∀ k, ∃ i, q.1 (k + 1) = child (q.1 k) i ∧ Kid p ω false (q.1 k) i

/-- The disk `m` catches the slice with the inner slots `V j`: a point `x`, closer to every late disk than any set `F a` which does not contain it, and near slots of the slice. -/
def Catches {B : ℕ} (F : Fin B → Set ST1.Sphere) (V : ℕ → List ℕ) (m : S12.Address) : Prop :=
  ∃ (x : ST1.Sphere) (ε : ℝ), 0 < ε ∧ (∀ a, x ∉ F a → Disjoint (Metric.closedBall x ε) (F a)) ∧
    (∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) m = some c → ∀ y ∈ c.disk.cell, dist (p.placement ω j y) x < ε) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∃ v ∈ V j, ∃ (a : S12.Address) (c : _), finiteCaller (p.finite j ω) a = some c ∧ v ∈ c.disk.boundary ∧
      ∀ y ∈ c.disk.cell, dist (p.placement ω j y) x < η) ∧
    ∀ K : ℕ, ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) m = some d ∧ 0 < (mosaicTrace (p.finite j ω) m).length ∧
      ∃ T : Finset ℕ, K < T.card ∧ ∀ v ∈ T, v ∈ d.disk.boundary ∧ v ∈ V j

end defs

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- One radius for finitely many closed sets. -/
theorem radius {B : ℕ} {F : Fin B → Set ST1.Sphere} (hF : ∀ a, IsClosed (F a)) (x : ST1.Sphere) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, x ∉ F a → Disjoint (Metric.closedBall x ε) (F a) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a, x ∉ F a → Disjoint (Metric.closedBall x ε) (F a) := by
    refine eventually_all.2 fun a => ?_
    by_cases hx : x ∈ F a
    · exact .of_forall fun _ h => absurd hx h
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hF a).isOpen_compl x hx
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε _
    exact disjoint_left.2 fun y hy => h1 (Metric.closedBall_subset_ball hε.2 hy)
  obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem alive_trace (H : Sample p ω) {a : S12.Address} (ha : Present p ω a) :
    ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ 0 < (callerTrace (p.finite j ω).2.1 c).length := by
  obtain ⟨v, hv⟩ := ha
  exact (P872.present_ae (H.node a)).2 v hv (H.life a v hv)

/-- An arc has many slots. -/
theorem arc_many (H : Sample p ω) {a : S12.Address} {S : ℕ → Set ℕ} (h : ArcAt p ω a S) (K : ℕ) :
    ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) a = some d ∧ ∃ T : Finset ℕ, K < T.card ∧ ∀ v ∈ T, v ∈ d.disk.boundary ∧ v ∈ S j := by
  obtain ⟨lo, len, α, ℓ, hℓ, -, hlen, hS⟩ := h
  have h0 : Tendsto (fun j => ((K : ℕ) : ℝ) / p.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop H.scale
  filter_upwards [hS, lt_of_limits H.scale h0 hlen hℓ 0] with j ⟨d, h1, h2, h3⟩ h4
  have hnd := P656.boundary_nodup d.disk (P505.finiteCaller_injective _ _ h1)
  refine ⟨d, h1, (((d.disk.boundary.drop (lo j)).take (len j))).toFinset, ?_, fun v hv => ?_⟩
  · rw [List.toFinset_card_of_nodup ((hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)), List.length_take, List.length_drop]
    omega
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (List.mem_toFinset.1 hv)
    rw [List.getElem?_take] at ht
    split_ifs at ht with h5
    rw [List.getElem?_drop] at ht
    refine ⟨List.mem_of_getElem? ht, ?_⟩
    rw [h3]
    exact ⟨lo j + t, by omega, by omega, ht⟩

/-- **From an arc to a way**: all late disks of the way catch every slice which contains the arc. -/
theorem way_of (H : Sample p ω) (hP : PathSupply p ω) {B : ℕ} {F : Fin B → Set ST1.Sphere} (hF : ∀ a, IsClosed (F a))
    {a : S12.Address} (ha : Present p ω a) {S : ℕ → Set ℕ} (hS : ArcAt p ω a S) :
    ∃ q, Way p ω a q ∧ ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ V : ℕ → List ℕ, (∀ᶠ j in atTop, ∀ v ∈ S j, v ∈ V j) → Catches p ω F V m := by
  obtain ⟨b, T, x, h0, -, h1, h2, h3⟩ := hP a ha S hS
  obtain ⟨ε, hε, h4⟩ := radius hF x
  obtain ⟨K, hK⟩ := h3 ε hε
  have cell : ∀ {j : ℕ} {a : S12.Address} {c}, finiteCaller (p.finite j ω) a = some c → ∀ {η : ℝ}, (∀ y ∈ finitePrimaryCell p ω j a, dist y x < η) →
      ∀ y ∈ c.disk.cell, dist (p.placement ω j y) x < η := by
    intro j a c hc η h y hy
    refine h _ ?_
    unfold finitePrimaryCell
    rw [hc]
    exact ⟨y, hy, rfl⟩
  refine ⟨(b, K), ⟨h0, fun k => (h1 k).1, h2⟩, fun k hk m hm V hV => ⟨x, ε, hε, h4, ?_, fun η hη => ?_, fun N => ?_⟩⟩
  · filter_upwards [hm, hK k hk] with j j1 j2 c hc
    exact cell (j1.symm.trans hc) j2
  · obtain ⟨K', hK'⟩ := h3 η hη
    filter_upwards [hK' K' le_rfl, arc_many H (h1 K').2.1 0, (h1 K').2.2, hV] with j j1 ⟨d, j2, T', j3, j4⟩ j5 j6
    obtain ⟨v, hv⟩ := Finset.card_pos.1 j3
    exact ⟨v, j6 v (j5 (j4 v hv).2), _, d, j2, (j4 v hv).1, cell j2 j1⟩
  · filter_upwards [hm, alive_trace H (h1 k).1, arc_many H (h1 k).2.1 N, (h1 k).2.2, hV] with j j1 ⟨c, j2, j3⟩ ⟨d, j4, T', j5, j6⟩ j7 j8
    cases j2.symm.trans j4
    refine ⟨c, j1.trans j2, by simpa [mosaicTrace, j1.trans j2] using j3, T', j5, fun v hv => ⟨(j6 v hv).1, j8 v (j7 (j6 v hv).2)⟩⟩

/-! ### Leaves far down catch slices -/

/-- What catches a slice of an admissible schedule misses all sets which the slice misses. -/
theorem escapes_of {B : ℕ} {F : Fin B → Set ST1.Sphere} {h : ℕ} {m : MosaicMarks} (ha : eventuallyAdmissible p ω h m) {i t : ℕ} {r : MosaicRequest}
    {n : S12.Address} (hr : (mosaicRequests h)[i]? = some r) (hrc : r.isChunk = true) (ht : (mosaicRequests h)[t]? = some (.terminal n .start))
    (hu : isRing r = true → ∃ s, Under (child r.address s) n) {V : ℕ → List ℕ} (hC : Catches p ω F V n)
    (hV : ∀ᶠ j in atTop, ∃ q, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = some q ∧ ∀ v ∈ V j, v ∈ P875.sliceLabels q false) :
    Escapes p ω F h m i r := by
  obtain ⟨x, ε, hε, h1, h2, h3, h4⟩ := hC
  refine ⟨t, n, ht, hu, fun a hd => ?_, fun K => ?_⟩
  · -- the point lies in the place of the slice
    have hx : x ∈ limPlace p ω h m i := by
      refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun η hη => ?_
      obtain ⟨j, ⟨j1, j2, q, j3, j4⟩, v, hv, b, c, j5, j6, j7⟩ := ((((eventually_ge_atTop k).and (ha.and hV)).and (h3 η hη)).exists)
      obtain ⟨d, ⟨e, rfl⟩, hdv⟩ := P874.boundary_side j6
      have hy := P506.sideOrigin_mem_trace _ (c.disk.dart e)
      set y := sideOrigin _ (c.disk.dart e)
      have hq : q.request.isChunk = true := by
        rw [Option.some.inj ((P1685.piece_read j3).1.symm.trans hr)]; exact hrc
      obtain ⟨-, k2, k3⟩ := P1685.chunk_data j3 (j2.2.1 q (List.mem_of_getElem? j3)) hq
      obtain ⟨g, g1, g2, -, g3⟩ := P1685.slice_mem.1 (j4 v hv)
      have hyq : y ∈ q.cell := k2 (k3 _ _ g v g1 g2 g3 _ hdv hy)
      refine ⟨p.placement ω j y, mem_iUnion₂.2 ⟨j, j1, ?_⟩, by rw [dist_comm]; exact j7 y (P872.mem_edge e hy)⟩
      change _ ∈ retainedCell p j ω h m i
      rw [P537.retainedCell_of_getElem p j ω h m i q j3]
      exact ⟨y, hyq, rfl⟩
    refine (h1 a (disjoint_left.1 hd hx)).mono_left ?_
    refine upperLimit_subset Metric.isClosed_closedBall ?_
    filter_upwards [h2] with j hj y hy
    unfold retainedCell mosaicPieceAt at hy
    cases hq : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[t]? with
    | none => simp [hq] at hy
    | some q =>
      rw [hq, Option.map_some, Option.getD_some] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨g1, g2⟩ := P1685.piece_read hq
      have g3 := Option.some.inj (g1.symm.trans ht)
      rw [g3] at g2
      rw [g2] at hz
      change z ∈ ((mosaicState (p.finite j ω) n 0).map (·.disk.cell)).getD ∅ at hz
      cases hc : mosaicCaller (p.finite j ω) n with
      | none => simp [mosaicState, hc] at hz
      | some c =>
        rw [state_zero hc] at hz
        exact (hj c hc z hz).le
  · filter_upwards [h4 K, hV] with j ⟨d, j1, j2, T, j3, j4⟩ ⟨q, j5, j6⟩
    exact ⟨d, j1, j2, T, j3, fun v hv => ⟨(j4 v hv).1, q, j5, j6 v (j4 v hv).2⟩⟩

end CriticalFK.P1799
#print axioms CriticalFK.P1799.way_of
#print axioms CriticalFK.P1799.escapes_of
