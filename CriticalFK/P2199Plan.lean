import CriticalFK.P2199Twin
import CriticalFK.P2199Halt
import CriticalFK.P2025Plan
import CriticalFK.P2217
import CriticalFK.P2219

/-! PLAN of P2199 for `P2025.Gap1` (rims of the entries of twin blocks). **Idea**: an entry is a caller from a time s on (`P2199Entry`: s = 0 and the whole rim from its root, or the rim which is left at a stop, from the active slot). The place of a slot is named by the negative children which swallow it, one inside the
other (`P2178Defs`: `Falls`, `Loc`); the names read sides, births, signs, sources and cells only, so twin entries have the same names (`P2199Names`, `P2199Twin`), and named slots are dense. Everything is proved except ONE statement about one surface: close slots have close edges. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P701 P1621 P1622 P1624 P1996 P1998 P2025
open P2178 (Smooth Steps Plenty)

/-- Close slots have close edges, for EVERY kind of surface. This is `P2178.Gap2` without the restriction to the kind `.free` and to standard Borel sample spaces: for every caller a and every sequence of steps with a limit time before the end of its life, if the numbers of two slots of one side differ by at most
δ times the scale, their edges have distance less than ε, for all large sizes; the same on the whole rim of a.
Idea: as in the plan of P2178, sample by sample. Let the proof of P2218 end in a lemma `P1860.Fit y ω → … → Smooth y ω` about ONE sample; `P2078.fit` gives `Fit` almost surely for every kind, `P2217.fine_ae` gives `NodeTyp` and `P2219.ready_ae` gives `Ready` for every kind. Then this gap is the line
`filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy] with ω a b using smooth_of a b`, and `P2199.smooth_free` gives `P2178.Gap2` back. If P2218 used `.free` anywhere: tools `P1847.window_near`, `survivor_near`, `P1860.trunk_end`, `P1867.RingRun.mesh`, `P1824.Mesh` are for all kinds. -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω), IsSurface κ y → ∀ᵐ ω ∂y.primary.law, Smooth y ω

/-- The gap of P2178 is a special case. -/
theorem smooth_free (h : CriticalFK.P2199.Gap1) : CriticalFK.P2178.Gap2 := fun Ω _ _ y hy => h .free Ω y hy

/-- Almost every sample of every surface is `Fine`. -/
theorem fine_ae (g1 : CriticalFK.P2199.Gap1) (s1 : CriticalFK.S48.TreeExists) (s2 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    ∀ᵐ ω ∂y.primary.law, Fine P2217.rule y ω := by
  filter_upwards [P2078.fit s1 s2 hy, P2217.fine_ae s1 s2 hy, P2219.ready_ae s1 s2 hy, g1 κ Ω y hy] with ω a1 a2 a3 a4
  exact ⟨a1, P2217.steps_of a1 a2, a4, halts_of a1 a4, P2219.plenty_of a3 _ _⟩

theorem entry_list {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : LocalChartType) (s : Ω × MosaicMarks) (ι j : ℕ) : ∃ l : List ℕ, entryFace x e s ι j = l.zipIdx := by
  unfold entryFace
  cases blockEntry e.1 e.2 (x.primary.finite j s.1) (x.primary.scale j) s.2 ι with
  | none => exact ⟨[], rfl⟩
  | some d => exact ⟨d.disk.boundary, rfl⟩

/-- **Two good samples.** -/
theorem rims_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {K : Set ℂ} {U : Window} {e e' : LocalChartType}
    {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} {g : P2178.Rule} (hS : Fine g x q.1.1) (hS' : Fine g y q.2.1) (ht : 0 < t) (ha : a ≠ 0) (hd : Function.Injective (surfaceInput x q.1.1).2.1.1.1.2)
    (hp : TwinPieces x y z a K U e e' q) (hT : TwinTrees x y L N t e e' q) (A : Seated x e.1 e.2 q.1 (trees L e.1 e.2 q.1)) (A' : Seated y e'.1 e'.2 q.2 (trees N e'.1 e'.2 q.2)) :
    EntryRims x y L N t z a e e' q := by
  intro ι
  obtain ⟨-, -, hl, -, -, -, hc, -⟩ := hp
  have hlen : (compiledLayout e.1 e.2).terminals.length = (compiledLayout e'.1 e'.2).terminals.length := hl.2.2.2.2.2.1
  have hcell : ∀ r, cellsOf y e'.1 e'.2 q.2 ι r = affineSphere z a ⁻¹' cellsOf x e.1 e.2 q.1 ι r := fun r => by
    have := hc (Encodable.encode (α := RefineCode) (.inl (ι,r)))
    have hr : refineCode (Encodable.encode (α := RefineCode) (.inl (ι,r))) = .inl (ι,r) := by
      unfold refineCode; rw [Encodable.encodek]; rfl
    unfold cellsOf limitOf
    unfold P701.pieceSet at this
    rwa [hr] at this
  obtain ⟨l1, h1⟩ := A ι
  obtain ⟨l2, h2⟩ := A' ι
  have hTι := hT ι
  rcases h1 with ⟨r1, f1⟩ | ⟨a₁, s, p, w, S⟩ <;> rcases h2 with ⟨r2, f2⟩ | ⟨a₂, s', p', w', S'⟩
  · have z1 := l1.congr' (f1.mono fun j hj => show _ = (0 : ℝ) by rw [hj]; simp)
    have z2 := l2.congr' (f2.mono fun j hj => show _ = (0 : ℝ) by rw [hj]; simp)
    rw [tendsto_nhds_unique z1 tendsto_const_nhds] at l1
    rw [tendsto_nhds_unique z2 tendsto_const_nhds, ← zero_div t] at l2
    exact converts_of ht hS.scale hS'.scale (entry_list x e q.1 ι) (entry_list y e' q.2 ι) l1 l2 fun φ ψ h0 h1 h2 => absurd h2 (not_lt.2 (h0.trans h1.le))
  · exfalso
    have := S'.root
    rw [hTι] at this; unfold convertTree at this; rw [r1] at this; cases this
  · exfalso
    rw [hTι] at r2; unfold convertTree at r2; rw [S.root] at r2; cases r2
  · exact seat_converts hS hS' ht ha hd hTι hcell (by rw [hlen]) (entry_list x e q.1 ι) (entry_list y e' q.2 ι) l1 l2 S S'

/-- **`P2025.Gap1` from the open statement.** -/
theorem Gap1_plan (g1 : CriticalFK.P2199.Gap1) (s1 : CriticalFK.S48.TreeExists) (s2 : CriticalFK.S48.FanTheorem) (s3 : CriticalFK.S02.T1_1) (s4 : CriticalFK.S08.P5_9) : CriticalFK.P2025.Gap1 := by
  have b := seated_ae s1 s2 s3 s4
  have good : ∀ {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}, IsSurfaceBlocks κ x T F L → ∀ {A : Type} [MeasurableSpace A] {μ : Measure A}
      {q : A → Ω × MosaicMarks}, Measurable q → μ.map q ≪ x.primary.law.prod mosaicMarkLaw → ∀ᵐ i ∂μ, Fine P2217.rule x (q i).1 ∧ Function.Injective (surfaceInput x (q i).1).2.1.1.1.2 := by
    intro κ Ω _ x T F L hx A _ μ q hq h
    exact ae_of_ae_map (p := fun s => Fine P2217.rule x s.1 ∧ Function.Injective (surfaceInput x s.1).2.1.1.1.2) hq.aemeasurable
      (h.ae_le (Measure.quasiMeasurePreserving_fst.ae ((fine_ae g1 s1 s2 hx.1).and (P703.surface_marks hx.1))))
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht _ z a K U ha _ _ A _ μ q _ hq h1 h2 _
  filter_upwards [good hx hq.fst h1, good hy hq.snd h2, along b hx hq.fst h1, along b hy hq.snd h2] with i ⟨c1, c2⟩ ⟨c3, _⟩ d1 d2 e e' hp _ hT _ _
  obtain ⟨⟨hc, hR, -⟩, ⟨hc', hR', -⟩, -, hg, hg', -⟩ := id hp
  exact rims_of c1 c3 ht ha c2 hp hT (d1 _ hc hR hg.1 _) (d2 _ hc' hR' hg'.1 _)

end CriticalFK.P2199
#print axioms CriticalFK.P2199.Gap1_plan
