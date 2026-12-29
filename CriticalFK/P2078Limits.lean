import CriticalFK.P1996Plan
import CriticalFK.P1847
import CriticalFK.P2066Side

/-! P2078: `P1996.Gap1`, limits of windows and remaining cells. Everything is said at ONE good sample (`P1860.Fit`), for all addresses, all times and all sequences of steps.
The scheme is that of `P1847`, with the limit cells `core` of the children in place of the loops of the sphere; births are the jumps of the tree by `P2066.Facts`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2078
open S08 I01 P1153 P1374 P1823 P1847
open P2036 (nd)
open P598 (core rest kid BornAt nodeAt lifeOf)
open P1587 (rawCore)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The chart `marks` at this sample. -/
abbrev Φ (x : RawSurfaceData Ω) (ω : Ω) : ST1.Sphere ≃ₜ ST1.Sphere := gaugeMap .marks (x.sphere ω).1

theorem core_chart (a : S12.Address) : core .marks (surfaceInput x ω) a = Φ x ω '' rawCore (surfaceInput x ω) a := rfl

/-- The core of a caller is filled by the finite cells, along all sizes. -/
theorem core_near (S : P1860.Fit x ω) (a : S12.Address) {z : ST1.Sphere} (hz : z ∈ rawCore (surfaceInput x ω) a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε := by
  refine P1824.fill_of S.sam.fine (fun ε hε => ?_) S.cells a z hz ε hε
  obtain ⟨A, hA⟩ := S.mesh ε hε
  obtain ⟨n, hn⟩ := (A.finite_toSet.image (Encodable.encode (α := S12.Address))).bddAbove
  refine ⟨n+1, fun e he => ?_⟩
  have hnA : e ∉ A := fun h => by have := hn (mem_image_of_mem _ h); omega
  exact hA e ⟨hnA, P1160.present_all S.sam.fine.good e⟩

/-- **The limit of the finite cells of a caller is its core.** -/
theorem cell_limit (S : P1860.Fit x ω) (a : S12.Address) : spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) = rawCore (surfaceInput x ω) a := by
  refine (S.sam.fine.limit_subset S.cells a).antisymm fun z hz => ?_
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, hj⟩ := ((core_near S a hz hε).and (eventually_ge_atTop k)).exists
  exact ⟨w, mem_iUnion₂.2 ⟨j, hj, hw⟩, hd⟩

/-! ### Births and steps -/

/-- A birth has its step in the finite traces. -/
theorem kid_of (S : P1860.Fit x ω) {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt (surfaceInput x ω) a i k τ) :
    ∃ I, Kid x.primary ω a (nd (surfaceInput x ω) a) τ I i := by
  have F := P2066.facts_of S
  have hv := F.tree.node a
  have H := S.sam.fine
  obtain ⟨g1, g2⟩ := F.jump_of h
  obtain ⟨I, σ, h1, h2, h3⟩ := P1483.kid_step H.base H.full hv i
  have h4 := P1848.kid_perim H hv h2 h3
  obtain rfl : τ = σ := F.tree.ties a τ σ g1 (g2.symm.trans h4.symm)
  exact ⟨I, h2, h3⟩

/-- The child which is cut off at a jump is born there. -/
theorem born_of (S : P1860.Fit x ω) {a : S12.Address} {i : ℕ} {τ : ℝ≥0} {I : ℕ → ℕ} (h0 : G (path (nd (surfaceInput x ω) a)) τ ≠ 0)
    (h : Kid x.primary ω a (nd (surfaceInput x ω) a) τ I i) : ∃ k, BornAt (surfaceInput x ω) a i k τ := by
  have F := P2066.facts_of S
  exact F.born_of h0 (P1848.kid_perim S.sam.fine (F.tree.node a) h.1 h.2).symm

/-- The children which a cuts off at a time in Q, before the chart. -/
def kidsRaw (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (Q : ℝ≥0 → Prop) : Set ST1.Sphere :=
  ⋃ i ∈ {i | ∃ k τ, BornAt (surfaceInput x ω) a i k τ ∧ Q τ}, rawCore (surfaceInput x ω) (kid a i)

/-- The same in the chart `marks`, closed. -/
def kids (v : SurfaceInput) (a : S12.Address) (Q : ℝ≥0 → Prop) : Set ST1.Sphere := closure (⋃ i ∈ {i | ∃ k τ, BornAt v a i k τ ∧ Q τ}, core .marks v (kid a i))

theorem kids_chart (a : S12.Address) (Q : ℝ≥0 → Prop) : kids (surfaceInput x ω) a Q = Φ x ω '' closure (kidsRaw x ω a Q) := by
  rw [(Φ x ω).image_closure, kidsRaw, image_iUnion₂]; rfl

/-- **Lower bound**: if every child born at a time in Q lies in the finite sets from some size on, all these children lie in the limit. -/
theorem lower (S : P1860.Fit x ω) {a : S12.Address} {Q : ℝ≥0 → Prop} {A : ℕ → Set ST1.Sphere}
    (hin : ∀ (σ : ℝ≥0) K m, Q σ → Kid x.primary ω a (nd (surfaceInput x ω) a) σ K m → ∀ᶠ j in atTop, finitePrimaryCell x.primary ω j (P873.child a m) ⊆ A j) :
    closure (kidsRaw x ω a Q) ⊆ spatialUpperLimit A := by
  refine closure_minimal (fun z hz => ?_) (isClosed_iInter fun k => isClosed_closure)
  obtain ⟨i, ⟨k, τ, hb, hq⟩, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨I, hI⟩ := kid_of S hb
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, h4, h5⟩ := ((core_near S _ hz hε).and ((hin τ I i hq hI).and (eventually_ge_atTop k))).exists
  rw [P2066.kid_child] at hw
  exact ⟨w, mem_iUnion₂.2 ⟨j, h5, h4 hw⟩, hd⟩

/-- **Upper bound**: if points of the finite sets are near children cut off at a time in Q, the limit lies in the closure of these children. -/
theorem upper (S : P1860.Fit x ω) {a : S12.Address} {Q : ℝ≥0 → Prop} {A : ℕ → Set ST1.Sphere}
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ (V : Ultrafilter ℕ) (J : ℕ → ℕ), Tendsto J V atTop → ∀ z : ℕ → ST1.Sphere,
      (∀ᶠ N in (V : Filter ℕ), z N ∈ A (J N)) → NearKid x.primary ω a (nd (surfaceInput x ω) a) Q ε V J z) :
    spatialUpperLimit A ⊆ closure (kidsRaw x ω a Q) := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ A j, dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  obtain ⟨σ, hσ, h0, K, m, hk, hw⟩ := hnear (ε / 4) (by positivity) V J hJ' y (.of_forall hy)
  have hch : ∀ N, ∃ w, (∃ w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m), dist (y N) w < ε / 4) →
      w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m) ∧ dist (y N) w < ε / 4 := fun N => by
    by_cases h : ∃ w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m), dist (y N) w < ε / 4
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
    · exact ⟨y N, fun h' => absurd h' h⟩
  choose w hw' using hch
  -- a limit point of the near points lies in the core of the child
  obtain ⟨u, -, hu⟩ := (isCompact_univ (X := ST1.Sphere)).ultrafilter_le_nhds (V.map w) (by simp)
  have hu' : Tendsto w V (𝓝 u) := hu
  have hcore : u ∈ rawCore (surfaceInput x ω) (kid a m) := by
    rw [← cell_limit S, P2066.kid_child]
    refine mem_iInter.2 fun k => mem_closure_of_tendsto hu' ?_
    filter_upwards [hw, hJ'.eventually (eventually_ge_atTop k)] with N h1 h2
    exact mem_iUnion₂.2 ⟨J N, h2, (hw' N h1).1⟩
  obtain ⟨k, hb⟩ := born_of S h0 hk
  refine ⟨u, mem_iUnion₂.2 ⟨m, ⟨k, σ, hb, hσ⟩, hcore⟩, ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := (hw.and ((Metric.tendsto_nhds.1 hu' (ε / 4) (by positivity)).and
    (hV ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε / 4 by positivity))))).exists
  linarith [dist_triangle4 z (y N) (w N) u, hd N, (hw' N h2).2]

/-! ### Sequences of steps -/

/-- **Lower bound for windows**: only the limits of the two steps are needed, also if a jump falls on an end. -/
theorem window_lower (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f h : ℕ → ℕ} {s t : ℝ}
    (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s)) (hh : Tendsto (fun j => (h j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 t))
    (hA : ∀ᶠ j in atTop, exploredCell (x.primary.finite j ω) a (f j) (h j) ⊆ A j) :
    kids (surfaceInput x ω) a (fun τ => s < τ ∧ (τ : ℝ) < t) ⊆ spatialUpperLimit fun j => gaugePlacement .marks x ω j '' A j := by
  have g := S.sam.fine.base
  have hv := (P2066.facts_of S).tree.node a
  rw [kids_chart, P591.gaugePlacement_image]
  refine image_mono (lower S fun σ K m hσ hk => ?_)
  filter_upwards [hA, hk.2, lt_ev g tendsto_id hf (at_tendsto g hv hk.1) hσ.1, lt_ev g tendsto_id (at_tendsto g hv hk.1) hh hσ.2] with j r1 ⟨e, c, q1, q2, q3⟩ r2 r3
  rw [kid_cell q3]
  exact image_mono fun y hy => r1 ⟨K j, e, le_of_lt r2, r3, q1, Or.inl hy⟩

/-- **Upper bound for windows** between two stops. -/
theorem window_upper (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f h : ℕ → ℕ} {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ) ≤ (life (nd (surfaceInput x ω) a)).toReal)
    (hf : Stop x.primary ω a (nd (surfaceInput x ω) a) 1 f s) (hh : Stop x.primary ω a (nd (surfaceInput x ω) a) 0 h t)
    (hA : ∀ᶠ j in atTop, A j ⊆ exploredCell (x.primary.finite j ω) a (f j) (h j)) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) ⊆ P1996.span (surfaceInput x ω) a s t := by
  have H := S.sam.fine
  have hv := (P2066.facts_of S).tree.node a
  change _ ⊆ kids (surfaceInput x ω) a (fun τ => s < τ ∧ τ < t)
  rw [kids_chart, P591.gaugePlacement_image]
  refine image_mono (upper S fun ε hε V J hJ z hz => ?_)
  exact window_near H.base H.flags H.sweep hv hf hh hst (P1848.le_top_of_life ht) (fun u τ h6 h7 => (P1160.node_good H.good hv).jumps h6 ((NNReal.coe_le_coe.2 h7).trans ht)) hε hJ
    ((hz.and (hJ.eventually hA)).mono fun N hN => image_mono hN.2 hN.1)

/-- **Lower bound for remaining cells.** -/
theorem rest_lower (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f : ℕ → ℕ} {s : ℝ}
    (hf : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s))
    (hA : ∀ᶠ j in atTop, ∃ y, requestState (x.primary.finite j ω) a (f j) = some y ∧ y.disk.cell ⊆ A j) :
    kids (surfaceInput x ω) a (fun τ => s < τ) ⊆ spatialUpperLimit fun j => gaugePlacement .marks x ω j '' A j := by
  have H := S.sam.fine
  have hv := (P2066.facts_of S).tree.node a
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all H.good) H.requests a
  rw [kids_chart, P591.gaugePlacement_image]
  refine image_mono (lower S fun σ K m hσ hk => ?_)
  filter_upwards [hA, hk.2, lt_ev H.base tendsto_id hf (at_tendsto H.base hv hk.1) hσ, hn] with j ⟨y, r1, r1'⟩ ⟨e, c, q1, q2, q3⟩ r2 r3
  obtain ⟨w, -, h4, h5⟩ := P1484.child_sub r3 (le_of_lt r2) r1 q1
  rw [kid_cell q3]
  exact image_mono ((h4.trans h5).trans r1')

/-- **Upper bound for remaining cells** at a stop. -/
theorem rest_upper (S : P1860.Fit x ω) {A : Parts x.primary ω} {a : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0} (hs : (s : ℝ) < (life (nd (surfaceInput x ω) a)).toReal)
    (hf : Stop x.primary ω a (nd (surfaceInput x ω) a) 1 f s) (hA : ∀ᶠ j in atTop, ∃ y, requestState (x.primary.finite j ω) a (f j) = some y ∧ A j ⊆ y.disk.cell) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) ⊆ rest .marks (surfaceInput x ω) a s := by
  have H := S.sam.fine
  have hv := (P2066.facts_of S).tree.node a
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all H.good) H.requests a
  change _ ⊆ kids (surfaceInput x ω) a (fun τ => s < τ)
  rw [kids_chart, P591.gaugePlacement_image]
  refine image_mono (upper S fun ε hε V J hJ z hz => ?_)
  exact survivor_near H.base H.flags H.sweep H.stop hv hn (fun u τ h6 h7 => (P1160.node_good H.good hv).jumps h6 h7) hf hs hε hJ
    ((hz.and (hJ.eventually hA)).mono fun N ⟨h6, y, h7, h8⟩ => ⟨y, h7, image_mono h8 h6⟩)

/-! ### The central lemma -/

/-- **Limits of windows and remaining cells at one good sample**, for ALL finite sets, addresses and times. -/
theorem limits_of (S : P1860.Fit x ω) (A : Parts x.primary ω) (a : S12.Address) (s t : ℝ≥0) :
    (FollowsWindow x.primary ω A a s t → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = P1996.span (surfaceInput x ω) a s t) ∧
    (FollowsRest x.primary ω A a s → spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = rest .marks (surfaceInput x ω) a s) := by
  have hv := (P2066.facts_of S).tree.node a
  constructor
  · rintro ⟨v, f, h, s', t', hv', e1, e2, hst, htl, hf, hh, hA⟩
    obtain rfl : s = s' := NNReal.eq e1
    obtain rfl : t = t' := NNReal.eq e2
    obtain rfl : nd (surfaceInput x ω) a = v := Sum.inr.inj (hv.symm.trans hv')
    refine (window_upper S hst htl hf hh (hA.mono fun j h => h.le)).antisymm ?_
    have := window_lower S (a := a) hf.1 hh.1 (hA.mono fun j h => h.ge)
    simp only [NNReal.coe_lt_coe] at this
    exact this
  · rintro ⟨v, f, s', hv', e1, hsl, hf, hA⟩
    obtain rfl : s = s' := NNReal.eq e1
    obtain rfl : nd (surfaceInput x ω) a = v := Sum.inr.inj (hv.symm.trans hv')
    refine (rest_upper S hsl hf (hA.mono fun j ⟨y, h1, h2⟩ => ⟨y, h1, h2.le⟩)).antisymm ?_
    have := rest_lower S (a := a) hf.1 (hA.mono fun j ⟨y, h1, h2⟩ => ⟨y, h1, h2.ge⟩)
    simp only [NNReal.coe_lt_coe] at this
    exact this

/-- Almost every sample is good, for surfaces of every kind. -/
theorem fit (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, P1860.Fit x ω :=
  (P1860.fit_ae h1 h3 hx).mono fun _ h => h.1

/-- **`P1996.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1996.Gap1 := by
  intro κ Ω _ x hx
  filter_upwards [fit h1 h3 hx] with ω S A a s t using limits_of S A a s t

end CriticalFK.P2078
#print axioms CriticalFK.P2078.Gap1_of
