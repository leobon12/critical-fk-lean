import CriticalFK.P1684Many
import CriticalFK.P1683

/-! P1684: the target `P1630.Gap3` from one statement on typical samples (`Spread`): a created and a consumed interface have many common slots, or
all common slots stand at the consumer position 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 P965 P1514 P1683
open P865 hiding reqs

variable {Ω : Type} [MeasurableSpace Ω]

/-- Along the sizes: for every number `K`, from some size on, at least `K` common slots, or all of them at the consumer position 0. -/
def Spread (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  ∀ K i k i' k' : ℕ, ∀ᶠ j in atTop, Wide (p.finite j ω) (p.scale j) h m K i k i' k'

theorem extraction_of {p : PrimaryData Ω} (hp : P1630.Extr p) : Extraction p := by
  rcases hp with hp | ⟨n, hp, -⟩
  · exact .inl hp.1
  · exact .inr ⟨n, hp⟩

theorem nice_of {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) (h1 : Sit x P (reqs c) m) (h2 : Clean x P (reqs c) m) :
    Nice c x P m where
  adm := adm_of hx.1
  sit := h1
  clean := h2
  marks := by conv_lhs => rw [← hx.2]
              rfl
  pre := fun r hr i hi j hj => hx.1.2.2.2.2.2.2.2.2.2 r hr r hr i hi j hj

theorem Gap3_from (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hW : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P1630.Extr p → ∀ h : ℕ, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      eventuallyAdmissible p z.1 h z.2 → Spread p z.1 h z.2) : CriticalFK.P1630.Gap3 := by
  intro Ω _ p hp B b hb c bound
  have pp := hp.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hk := extraction_of hp
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hT := typical_ae h1 h3 hk hp.limits
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  filter_upwards [hT', P1160.quiet_ae mt (hT.mono fun ω h => h.2), hW Ω p hp c.key.requests] with z a1 a2 a3 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz.2.1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := a3 (hR.mono fun j hj => hj.1)
  have W : ∀ᶠ j in atTop, ∀ i < (reqs c).length, ∀ k < 2, ∀ i' < (reqs c).length, ∀ k' < 2,
      Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (lots c) i k i' k'
  refine ⟨box1 _ _ (rowd c), ?_⟩
  filter_upwards [hR, sit_ev H, clean_ev H, W] with j k1 k2 k3 k4
  exact rows_of k1 (nice_of k1 k2 k3) fun i k i' k' h1 h2 h3 h4 => k4 i h1 k h2 i' h3 k' h4

end CriticalFK.P1684
#print axioms CriticalFK.P1684.Gap3_from
