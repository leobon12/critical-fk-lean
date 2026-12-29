import CriticalFK.P2200Pass
import CriticalFK.P2199Final
import CriticalFK.P2220
import CriticalFK.P2024Place
import CriticalFK.K19

/-! P2200: **`P2025.Gap2`**, the interfaces of passages of twin blocks convert. One surface: at almost every chart every passage of a block is a `P2200.pass_of` (`passes_ae`). Two surfaces: the passage number n of the block of x is the passage number n of the block of y, with the same number among
the sweeps (`P2024.sweepAt_twin`); `TwinSweeps` converts the side path, `TwinTrees` and `TwinPieces` the entries, so the passages are a `P2178.Track` (`track_of`) and the interfaces convert (`ports_convert`). The premise `EntryRims` is not used. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2200
open I01 P701 P1621 P1622 P1624 P1996 P1998 P2025 P2178 P2199

/-- Every passage of the block is one passage of a caller, with the entries of the block as its children. -/
def Passes : SurfaceStatement := fun x L c b z => Sound P2217.rule P2220.dir x z.1 ∧ Function.Injective (surfaceInput x z.1).2.1.1.1.2 ∧ (∃ y P m, c.Realized y P m) ∧
  ∀ (n i : ℕ) (A : S12.Address) τ τ', (c.groups.getD b.val [])[n]? = some i → (mosaicRequests c.key.requests)[i]? = some (.sweep A τ τ') →
    ∃ a p, ∃ s r : ℝ≥0, 0 < r ∧ Win (surfaceInput x z.1) a s r p (compiledLayout c b).terminals.length (trees L c b z) (cellsOf x c b z) ∧
      (L.cut c z).1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = (r : ℝ) ∧
      (∀ k, ∀ u < r, (L.cut c z).1.2.2 (sweepRank (mosaicRequests c.key.requests) i) u k = P598.sideOf p k (s + u) - P598.sideOf p k s) ∧
      Ports x z.1 a s (s + r) p fun o k => face x c z (i,o,(k : ℕ))

/-- Almost every sample of every surface is good for the names of consumed and created slots. -/
theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, Sound P2217.rule P2220.dir x ω := by
  filter_upwards [P1860.fit_ae h1 h3 hx, P2217.fine_ae h1 h3 hx, P2219.ready_ae h1 h3 hx, CriticalFK.P2237.Gap1_of h1 h3 κ Ω x hx] with ω a1 a2 a3 a4
  refine ⟨a1.1, P2217.steps_of a1.1 a2, a4, P2219.plenty_of a3 _ _, P2220.opposite_at a1.1 a1.2 fun b v hv => ?_⟩
  have := (a2 b).1
  unfold P1160.val at this
  rwa [hv] at this

/-- `P2177.site_ae` for the product measure. -/
theorem site_prod (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, P2177.Site x z.1 z.2 := by
  have sf := P599.marks_sfinite
  have hk := P1621.kind_of_surface hx
  have hp := P599.marked_of_surface κ x hx
  obtain ⟨hP, mt, -⟩ := P1468.marked_tree hp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P1860.fit_ae h1 h3 hx), P1160.quiet_ae mt ((P1692.base_ae hk h1 h3).mono fun ω h => h.2), P1867.good_ae h1 h3 hp] with z a b d
  exact ⟨a.1, a.2, d.2.1, b, d.2.2⟩

theorem passes_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces Passes := by
  intro κ Ω _ x T F L hb c hc _
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂allChartMeasure x.primary c, q z.1 := fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [up (sound_ae h1 h3 hb.1), up (P703.surface_marks hb.1), ae_restrict_of_ae (site_prod h1 h3 hb.1), P1997.ready_ae h1 h3 hb hc, P1997.placed_ae h1 h3 hb.1 c] with z a1 a2 S ⟨N, R⟩ H b
  obtain ⟨l, H⟩ := H b
  exact ⟨a1, a2, ⟨_, _, _, R.run.real 0⟩, fun n i A τ τ' e1 e2 => pass_of S R H e1 e2 _⟩

/-- Sweep number n of a block without repeated pieces is one place among the sweeps. -/
theorem place_iff {c : FiniteChartCode} {b : Fin c.blocks} (hc : c.Separable) {p q k k' : ℕ} (h : P2024.SweepAt c b k p) (h' : P2024.SweepAt c b k' q) : k = k' ↔ p = q := by
  obtain ⟨i, n, t, u, h1, h2, h3⟩ := h
  obtain ⟨i', n', t', u', h1', h2', h3'⟩ := h'
  constructor
  · rintro rfl
    obtain rfl : i = i' := P878.rank_injective MosaicRequest.isSweep h2 h2' rfl rfl (Option.some.inj (h3.symm.trans h3'))
    exact K19.place_unique hc h1 h1'
  · rintro rfl
    cases Option.some.inj (h1.symm.trans h1')
    have hd : (compiledLayout c b).sweeps.Nodup := by simp only [compiledLayout]; exact List.nodup_dedup _
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h3).1 hd).1 (h3.trans h3'.symm)

/-- **Two good samples.** -/
theorem sweeps_convert {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {K : Set ℂ} {U : Window} {e e' : LocalChartType}
    {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} (ht : 0 < t) (ha : a ≠ 0) (hp : TwinPieces x y z a K U e e' q) (hT : TwinTrees x y L N t e e' q) (hW : TwinSweeps x y L N t e e' q)
    (A : Passes x L e.1 e.2 q.1) (A' : Passes y N e'.1 e'.2 q.2) : SweepRims x y L N t z a e e' q := by
  obtain ⟨S, hd, hx, A⟩ := A
  obtain ⟨S', -, hx', A'⟩ := A'
  obtain ⟨⟨hc, -⟩, ⟨hc', -⟩, hl, -, -, -, hq, -⟩ := hp
  have hT0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have hcell : (fun ι r => affineSphere z a ⁻¹' cellsOf x e.1 e.2 q.1 ι r) = cellsOf y e'.1 e'.2 q.2 := by
    funext ι r
    have := hq (Encodable.encode (α := RefineCode) (.inl (ι,r)))
    have hr : refineCode (Encodable.encode (α := RefineCode) (.inl (ι,r))) = .inl (ι,r) := by
      unfold refineCode; rw [Encodable.encodek]; rfl
    unfold cellsOf limitOf
    unfold P701.pieceSet at this
    rw [hr] at this
    exact this.symm
  have main : ∀ (o : Bool) (n : ℕ) i i', (groupOf e)[n]? = some i → (groupOf e')[n]? = some i' → HasKind e.1 IsSweep i → ∀ l < 2, Converts x y t z a q.1.1 q.2.1 (face x e.1 q.1 (i,o,l)) (face y e'.1 q.2 (i',o,l)) := by
    rintro o n i i' g1 g2 ⟨w, g3, g4⟩ l hl2
    obtain ⟨n₀, τ, τ', rfl⟩ : ∃ n₀ τ τ', w = .sweep n₀ τ τ' := by
      cases w <;> simp only [IsSweep, MosaicRequest.isSweep, Bool.false_eq_true] at g4
      exact ⟨_, _, _, rfl⟩
    -- the number among the sweeps
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (by obtain ⟨_, _, _, hr⟩ := hx; exact P1997.row_of_group hr (List.mem_of_getElem? g1) g3 rfl)
    obtain ⟨i₂, n₁, σ, σ', f1, f2, f3⟩ := P2024.sweepAt_twin hx hx' (P1996.same_kinds hl) (fun _ _ _ _ _ _ h1 h2 h3 h4 => (place_iff hc h1 h2).trans (place_iff hc' h3 h4).symm) ⟨i, n₀, τ, τ', g1, g3, hk⟩
    cases Option.some.inj (g2.symm.trans f1)
    obtain ⟨w1, w2⟩ := hW k _ _ hk f3
    obtain ⟨b, p, s, r, hr, W, d1, d2, P⟩ := A n i n₀ τ τ' g1 g3
    obtain ⟨b', p', s', r', hr', W', d1', d2', P'⟩ := A' n i' n₁ σ σ' g2 f2
    -- the times in the unit of y
    obtain ⟨s, rfl⟩ : ∃ s₀, s = t.toNNReal * s₀ := ⟨_, (time_back ht s).symm⟩
    obtain rfl : r = t.toNNReal * r' := NNReal.eq (by
      rw [d1, d1'] at w1
      rw [NNReal.coe_mul, Real.coe_toNNReal _ ht.le, w1]; field_simp)
    have side : ∀ k, ∀ u < r', P598.sideOf p' k (s' + u) - P598.sideOf p' k s' = P598.sideOf (convertNode t p) k (s + u) - P598.sideOf (convertNode t p) k s := fun k u hu => by
      rw [← d2' k u hu, w2, P597.convertPath_apply t ht, side_unit ht, side_unit ht, ← mul_sub, mul_add, ← d2 k _ (by gcongr)]
      simp only [PiLp.smul_apply, smul_eq_mul]
    have W₁ := W.seen ht ha (z := z) hd
    have eT : (fun ι => convertTree t (trees L e.1 e.2 q.1 ι)) = trees N e'.1 e'.2 q.2 := funext fun ι => (hT ι).symm
    rw [eT, hcell, P1996.same_count hl] at W₁
    have al := W.alive
    rw [← mul_add] at al P
    exact ports_convert S S' ht ha hd hr' W.node al W'.alive (track_of W₁ W' side) P P' o ⟨l, hl2⟩
  exact ⟨main true, main false⟩

/-- **The task.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2025.Gap2 := by
  have b := passes_ae h1 h3
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht _ z a K U ha _ _ A _ μ q _ hq m1 m2 _
  filter_upwards [along b hx hq.fst m1, along b hy hq.snd m2] with i d1 d2 e e' hp _ hT hW _ _
  obtain ⟨⟨hc, hR, -⟩, ⟨hc', hR', -⟩, -, hg, hg', -⟩ := id hp
  exact sweeps_convert ht ha hp hT hW (d1 _ hc hR hg.1 _) (d2 _ hc' hR' hg'.1 _)

end CriticalFK.P2200
#check (CriticalFK.P2200.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2025.Gap2)
#print axioms CriticalFK.P2200.Gap2_of
