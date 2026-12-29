import CriticalFK.P1998Rel
import CriticalFK.P1622Assembly
import CriticalFK.P1856Repair
import CriticalFK.P1860
import CriticalFK.P1629Normal

/-! P1995: repaired text of `P1998.Gap8` = `P1998.MovedTwins`. The link of two inputs forgets the root point on the central loop, from which the central ring is cut
(`MosaicTime.start`). A block which contains the first chunk of this ring has no twin if the root points differ. New: `SameRoot`, one more clause of the link.
`TwinsBy` speaks of normal codes (`P1629.Normal`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-- The root point of the exploration of v', seen through w ↦ z + a w, is the one of v. The two explorations are nice, as the drawn ones are (`P1860.nice_ae`): an arbitrary exploration which the input shows
says nothing about the place where the central ring begins. -/
def SameRoot (z a : ℂ) (v v' : SurfaceInput) : Prop :=
  ∃ D D' : K13.Data, K13.Realizes v D ∧ K13.Realizes v' D' ∧ (∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n) ∧ (∀ n, K13.Met D'.1 n → P1860.NiceFan D'.1 n) ∧ affineSphere z a D'.2 = D.2

/-- `P1998.MovedLink` with the root point. -/
structure RootedLink (t : ℝ) (z a : ℂ) (U W : Window) (S : Finset ℂ) (ρ : ℝ) (m : ℕ) (v v' : FieldInput) : Prop where
  link : MovedLink t z a U W S ρ m v v'
  start : SameRoot z a v.1 v'.1

/-- `P1998.MovedCharts` for a relation R between local types (`I01.SameLocal`, or `P1856.SameLocal` with the wiring). -/
def ChartsBy (R : LocalChartType → LocalChartType → Prop) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (K : Set ℂ) (W : Window)
    (e e' : LocalChartType) (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e q.1 ∧ Good .marks y K (points W) e' q.2 ∧ R e e' ∧
    ∀ k, wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k

/-- `P1998.MovedTwins` over rooted links, for normal codes; the code of the twin is normal too. -/
def TwinsBy (R : LocalChartType → LocalChartType → Prop) : Prop :=
  ForPairs fun x y _ _ t => ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ e : LocalChartType, P1629.Normal e.1 → ∀ G : Set (_ × MosaicMarks), MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧
      (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ ρ, 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, RootedLink t z a U W S ρ m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map samples ∧
          ∀ᵐ q ∂Λ, ∃ e', (P1629.Normal e.1 ∧ P1629.Normal e'.1) ∧ ChartsBy R x y z a K W e e' (ptChart q.1,ptChart q.2)

/-- **New text of `P1998.MovedTwins`.** -/
def RootedTwins : Prop := TwinsBy I01.SameLocal
/-- The same with the wiring of the blocks. -/
def WiredTwins : Prop := TwinsBy P1856.SameLocal

theorem TwinsBy.mono {R R' : LocalChartType → LocalChartType → Prop} (hR : ∀ e e', R e e' → R' e e') (h : TwinsBy R) : TwinsBy R' := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e he G hG hg
  obtain ⟨E,e1,e2,e3⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e he G hG hg
  refine ⟨E,e1,e2,fun ρ hρ hS m Γ hΓ hl => ?_⟩
  obtain ⟨Λ,l1,l2,l3,l4⟩ := e3 ρ hρ hS m Γ hΓ hl
  exact ⟨Λ,l1,l2,l3,l4.mono fun q ⟨e',hN,h1,h2,h3,h4⟩ => ⟨e',hN,h1,h2,hR _ _ h3,h4⟩⟩

/-- `TwinsBy` for sets of charts, where a code is known to be normal only if a chart with this code occurs. -/
theorem TwinsBy.occurring {R : LocalChartType → LocalChartType → Prop} (h : TwinsBy R) : ForPairs fun x y _ _ t => ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U →
    ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
    ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), (G.Nonempty → P1629.Normal e.1) → MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧
      (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ ρ, 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, RootedLink t z a U W S ρ m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map samples ∧
          ∀ᵐ q ∂Λ, ∃ e', (P1629.Normal e.1 ∧ P1629.Normal e'.1) ∧ ChartsBy R x y z a K W e e' (ptChart q.1,ptChart q.2) := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G he hG hg
  rcases G.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅,fun _ => ⟨.empty,subset_rfl⟩,.of_forall fun _ h => h.elim,fun ρ _ _ m Γ _ _ => ⟨0,⟨inferInstance,?_,?_⟩,?_,?_,by simp⟩⟩
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _
    · simp
  · exact h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e (he hne) G hG hg

/-- One proof serves both local types. -/
theorem rooted_of_wired (h : WiredTwins) : RootedTwins := h

/-- **The new clause costs only that drawn explorations are nice** (`P1995.joint_nice`): where `P1998.link_family` has shared ends, it holds. So no other piece of the plan changes. -/
theorem root_supply {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {q q' : ProbabilityTheory.Kernel K13.Input K13.Data}
    [IsMarkovKernel q] [IsMarkovKernel q'] [SFinite (fieldInputLaw .marks x)] [SFinite (fieldInputLaw .marks y)]
    (hx : ∀ᵐ r ∂K13.jointInput x q, K13.Realizes r.1.1 r.2) (hy : ∀ᵐ r ∂K13.jointInput y q', K13.Realizes r.1.1 r.2)
    (nx : ∀ᵐ r ∂K13.jointInput x q, ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n) (ny : ∀ᵐ r ∂K13.jointInput y q', ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n)
    {Γ : Measure (Explored × Explored)} (hΓ : Couples (K13.jointInput x q) (K13.jointInput y q') Γ) {z a : ℂ} {V O : Window} {n : ℕ}
    (h : ∀ᵐ r ∂Γ, MovedEnds z a V O n r.1.2 r.2.2) : ∀ᵐ r ∂Γ, SameRoot z a r.1.1.1 r.2.1.1 := by
  filter_upwards [h,hΓ.fst_ae hx,hΓ.snd_ae hy,hΓ.fst_ae nx,hΓ.snd_ae ny] with r h1 h2 h3 h4 h5
  exact ⟨_,_,h2,h3,h4,h5,h1.spot⟩

theorem part_whole {x : PalmSample} (p : MosaicPiece x) : P1856.part p 0 1 = p.part 0 1 := by
  rfl

end CriticalFK.P1995
