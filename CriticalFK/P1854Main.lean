import CriticalFK.P1854Draw
import CriticalFK.P1854Law

/-! P1854: **the exploration on one sample space**: pair of fans with embedding and scene, a turn t of the frame, second tapes for the charts, spare
numbers. `sampled_of` gives the clause of K13 from what holds almost surely and from the two deterministic pieces (tour, shows). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open I01 S48 P1637
open K13 (depth)

/-! ### From the big sample to the data -/

/-- Turned scene, second tapes, turn, numbers. -/
def turned (p : Big) : Tur := (((p.1.1.1.1.turn p.1.1.2,p.1.2),p.1.1.2),outB p)
variable {Λ : Measure Scene}

/-- Numbers are single, by `CallersAt.once`. -/
theorem single_of {S : Scene} {τ : Tapes} (h : CallersAt S τ) (A B : Adr) (n : ℕ) (hA : number S τ A = some n) (hB : number S τ B = some n) : A = B :=
  h.once A B n (number_spec hA).1 (number_spec hB).1 (number_spec hA).2 (number_spec hB).2

theorem turned_law (hΛ : IsScene Λ) (hC : ChartLaws Λ) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    AEMeasurable turned (bigLaw Λ) ∧ (bigLaw Λ).map turned = turLaw Λ := by
  have := hΛ.prob
  obtain ⟨h1, h2⟩ := outB_law hC.numbers hC.touch (hA.mono fun p hp => single_of hp)
  have h3 := outB_turned hΛ.turned turn_meas h1 h2
  have m : Measurable fun p : Big => (((p.1.1.1.1.turn p.1.1.2,p.1.2),p.1.1.2) : (Scene × Tapes) × ℝ) := by
    have m1 : Measurable fun p : Big => (p.1.1.1.1,p.1.1.2) := measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd
    have m2 := turn_meas.comp m1
    exact (m2.fst.prodMk measurable_fst.snd).prodMk m2.snd
  exact ⟨m.aemeasurable.prodMk h1, h3⟩

/-- The data, with the true root point. -/
theorem data_turned (p : Big) (h : Shape p.1.1.1.1) :
    turData (turned p) = dataOf (p.1.1.1.1.turn p.1.1.2) p.1.2 (outB p) (rootPoint p.1.1.1.1 false) := by
  unfold turData turned
  dsimp only
  rw [rootAt_turn (h.disk false)]

/-- **Almost surely the data fit** the scene and its own tapes. -/
theorem fits_ae (hΛ : IsScene Λ) (hC : ChartLaws Λ) (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    ∀ᵐ p ∂bigLaw Λ, Shape p.1.1.1.1 ∧ NodesAt p.1.1.1.1 p.1.1.1.2 ∧ CallersAt p.1.1.1.1 p.1.1.1.2 ∧
      DataFits p.1.1.1.1 p.1.1.1.2 (turData (turned p)) := by
  have := hΛ.prob
  obtain ⟨mT, lT⟩ := turned_law hΛ hC hA
  -- the own tapes
  have q1 : Measure.QuasiMeasurePreserving (fun p : Big => p.1.1.1) (bigLaw Λ) (Λ.prod tapesLaw) :=
    Measure.QuasiMeasurePreserving.comp (g := fun p : ((Scene × Tapes) × ℝ) × Tapes => p.1.1) (f := Prod.fst)
      (Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := Prod.fst) Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_fst)
      Measure.quasiMeasurePreserving_fst
  have hS : ∀ᵐ a ∂Λ.prod tapesLaw, Shape a.1 := Measure.quasiMeasurePreserving_fst.ae hΛ.shape
  -- the tapes for the charts
  have t1 : ∀ {P : Tur → Prop}, (∀ᵐ q ∂turLaw Λ, P q) → ∀ᵐ p ∂bigLaw Λ, P (turned p) := fun h => ae_of_ae_map mT (lT.symm ▸ h)
  have n1 : ∀ᵐ q ∂turLaw Λ, let D := dataOf q.1.1.1 q.1.1.2 q.2 pole
      ∀ n k, K13.Met D.1 n → P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
        (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (K13.alone D.1).1 0 n) := by
    have h1 : MeasurePreserving (fun q : Tur => (q.1.1,q.2)) (turLaw Λ) ((Λ.prod tapesLaw).prod numbersLaw) :=
      (measurePreserving_fst (μ := Λ.prod tapesLaw) (ν := unif)).prod (MeasurePreserving.id numbersLaw)
    exact h1.quasiMeasurePreserving.ae hC.nodes
  filter_upwards [q1.ae hS, q1.ae hN, q1.ae hA, t1 ((tur_fst Λ).ae hA), t1 ((tur_fst Λ).ae (picks_good hC)), t1 ((tur_fst Λ).ae (picks_read hC)), t1 n1]
    with p a1 a2 a3 b1 b2 b3 b4
  refine ⟨a1, a2, a3, ?_⟩
  rw [data_turned p a1]
  exact fits_of a1 a2 b1 (fun A n h => outB_birth (single_of a3) h) b2 b3 b4

/-! ### The surface with its exploration -/

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → Seed}
  {K : Kernel (Core Z) EmbeddedPart} {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {S : Y → Scene}

theorem tapes_meas (hζ : Measurable ζ) (hq : Measurable q) : Measurable fun y => tapesOf ζ (q y) :=
  measurable_pi_iff.2 fun b => (hζ.comp ((measurable_pi_apply b).comp hq.snd.snd)).snd

theorem reading_prob (r : IsReading Φ ζ K μ q E S) : IsProbabilityMeasure μ := by
  have := r.isScene.prob
  exact ⟨by rw [← preimage_univ (f := S), ← Measure.map_apply r.scene MeasurableSet.univ]; exact measure_univ⟩

/-- The sample space: surface, turn, second tapes, spare numbers. -/
abbrev Wide (Y : Type) := ((Y × ℝ) × Tapes) × Numbers
def wideLaw (μ : Measure Y) : Measure (Wide Y) := ((μ.prod unif).prod tapesLaw).prod numbersLaw
def toBig (ζ : Z → Seed) (q : Y → Core Z) (S : Y → Scene) (w : Wide Y) : Big := ((((S w.1.1.1,tapesOf ζ (q w.1.1.1)),w.1.1.2),w.1.2),w.2)

theorem toBig_law (hζ : Measurable ζ) (r : IsReading Φ ζ K μ q E S) : MeasurePreserving (toBig ζ q S) (wideLaw μ) (bigLaw (μ.map S)) := by
  have := reading_prob r
  have := r.isScene.prob
  have h0 : MeasurePreserving (fun y => (S y,tapesOf ζ (q y))) μ ((μ.map S).prod tapesLaw) := ⟨r.scene.prodMk (tapes_meas hζ r.core), r.free⟩
  exact ((h0.prod (MeasurePreserving.id unif)).prod (MeasurePreserving.id tapesLaw)).prod (MeasurePreserving.id numbersLaw)

end CriticalFK.P1854
