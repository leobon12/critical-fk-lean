import CriticalFK.P1995Defs
import CriticalFK.P1995Use
import CriticalFK.P1995Plan
import CriticalFK.P1860

/-! P2067: repaired text of `P1995.Gap2`. `P1995.SameRoot` asked for ANY two explorations which the inputs show. The branches of an exploration are read from its signed field by a map which is
controlled for almost every field only, so an arbitrary such exploration says nothing about the place where the central ring begins. New: the two explorations are nice (`P1860.NiceFan`), as the drawn ones are. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995

/-- `P1995.SameRoot` for nice explorations. -/
def SameRoot (z a : ℂ) (v v' : SurfaceInput) : Prop :=
  ∃ D D' : K13.Data, K13.Realizes v D ∧ K13.Realizes v' D' ∧ (∀ n, K13.Met D.1 n → P1860.NiceFan D.1 n) ∧ (∀ n, K13.Met D'.1 n → P1860.NiceFan D'.1 n) ∧ affineSphere z a D'.2 = D.2

/-- `P1995.RootedLink` with the new clause. -/
structure RootedLink (t : ℝ) (z a : ℂ) (U W : Window) (S : Finset ℂ) (ρ : ℝ) (m : ℕ) (v v' : FieldInput) : Prop where
  link : MovedLink t z a U W S ρ m v v'
  start : SameRoot z a v.1 v'.1

theorem RootedLink.old {t : ℝ} {z a : ℂ} {U W : Window} {S : Finset ℂ} {ρ : ℝ} {m : ℕ} {v v' : FieldInput} (h : RootedLink t z a U W S ρ m v v') : P1995.RootedLink t z a U W S ρ m v v' := by
  exact ⟨h.link,h.start⟩

/-- `P1995.OnLinks` for the new link. -/
def OnLinks (S : LinkTopic) : Prop :=
  ForPairs fun x y _ _ t => ∀ (z a : ℂ) (Z : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
  ∀ ρ, 0 < ρ → (∀ s ∈ Z, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
  ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, RootedLink t z a U W Z ρ m (fieldInput x r.1) (fieldInput y r.2)) → S x y z a K W e G m Γ

/-- The other pieces of the plan of P1995, as typed, give the pieces for the new link. -/
theorem OnLinks.of_old {S : LinkTopic} (h : P1995.OnLinks S) : OnLinks S := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  exact h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ (hl.mono fun _ h => h.old)

/-- The copies here and the installed definitions say the same. -/
theorem OnLinks.iff {S : LinkTopic} : OnLinks S ↔ P1995.OnLinks S := by
  refine ⟨fun h => ?_,OnLinks.of_old⟩
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  exact h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ (hl.mono fun _ h => ⟨h.link,h.start⟩)

/-- **New text of `P1995.Gap2`.** -/
def ExactCuts : Prop := OnLinks fun x y z a _ _ e G m Γ => P1629.Normal e.1 → ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u →
  ∃ h' l' w₀, Exact x y z a e (r.1.1,u) r.2.1 h' l' w₀

/-- The present text would give the new one. -/
theorem cuts_of_old (h : P1995.Gap2) : ExactCuts := OnLinks.of_old h

/-- Almost every drawn exploration is nice (as `P1995.joint_shown`). -/
theorem joint_nice (H : P1860.CutInputs) (hi : FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel SurfaceInput K13.Data} (hq : K13.IsExploration q (inputLaw x)) : ∀ᵐ r ∂K13.jointInput x q, ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n := by
  have iq := hq.markov
  obtain ⟨p1,p2,p3,-⟩ := hi κ Ω x hx .marks (by decide)
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have e0 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
    unfold fieldInputLaw I01.inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
    conv_rhs => rw [← p2]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
    rfl
  have i1 : IsProbabilityMeasure (inputLaw x) := by rw [← e0]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  have h := P1860.nice_ae H hq
  rw [← e0, ← e] at h
  exact ae_of_ae_map (f := fun s : Explored => (s.1.1,s.2)) (p := fun r => ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n) (by fun_prop) h

/-- **The new clause costs nothing**: as `P1995.root_supply`. -/
theorem root_supply {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {q q' : ProbabilityTheory.Kernel K13.Input K13.Data}
    [IsMarkovKernel q] [IsMarkovKernel q'] [SFinite (fieldInputLaw .marks x)] [SFinite (fieldInputLaw .marks y)]
    (hx : ∀ᵐ r ∂K13.jointInput x q, K13.Realizes r.1.1 r.2) (hy : ∀ᵐ r ∂K13.jointInput y q', K13.Realizes r.1.1 r.2)
    (nx : ∀ᵐ r ∂K13.jointInput x q, ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n) (ny : ∀ᵐ r ∂K13.jointInput y q', ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n)
    {Γ : Measure (Explored × Explored)} (hΓ : Couples (K13.jointInput x q) (K13.jointInput y q') Γ) {z a : ℂ} {V O : Window} {n : ℕ}
    (h : ∀ᵐ r ∂Γ, MovedEnds z a V O n r.1.2 r.2.2) : ∀ᵐ r ∂Γ, SameRoot z a r.1.1.1 r.2.1.1 := by
  filter_upwards [h,hΓ.fst_ae hx,hΓ.snd_ae hy,hΓ.fst_ae nx,hΓ.snd_ae ny] with r h1 h2 h3 h4 h5
  exact ⟨_,_,h2,h3,h4,h5,h1.spot⟩

end CriticalFK.P2067
