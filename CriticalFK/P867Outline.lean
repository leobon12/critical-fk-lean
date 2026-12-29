import CriticalFK.P550Plan
import CriticalFK.P881Plan
import CriticalFK.P551Marks
import CriticalFK.P867Twins

/-! P867: the soft half of `P550.Gap4`. A dependent code has an integer relation which holds on ALL
its realizations. If no relation can hold at almost every stable sample, dependent codes are stable on a
null set of samples and marks only, and this null set is taken out of the support. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P867
open I01

/-- Both families of rows compile. -/
def Rows (c : FiniteChartCode) : Prop := P550.SizeRows c ∧ P550.TransportRows c

/-- The cuts of a request, and the axis which it cuts (text of `P1302Repair.lean`). -/
def times : MosaicRequest → List MosaicTime
  | .sweep _ t u | .chunk _ _ t u | .central t u => [t,u]
  | .terminal _ t => [t]
  | _ => []

def markAxis (rank : ℕ) : MosaicRequest → ℕ × S12.Address × ℚ × ℕ
  | .sweep a _ _ | .terminal a _ => (0,a,0,0)
  | .chunk a ε _ _ => (1,a,ε,rank)
  | .central _ _ => (2,[],0,0)
  | _ => (3,[],0,0)

/-- One neutral mark cuts one axis, at one place (`P1302.MarksSeparate`; not yet a clause of I01). -/
def MarksSeparate (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ i j : ℕ, ∀ a b : MosaicRequest, q[i]? = some a → q[j]? = some b →
    ∀ (lo hi lo' hi' : ℚ) (k : ℕ),
      MosaicTime.mark lo hi k ∈ times a → MosaicTime.mark lo' hi' k ∈ times b →
      lo = lo' ∧ hi = hi' ∧ markAxis (m.2[i]?.getD 0) a = markAxis (m.2[j]?.getD 0) b

abbrev Separate (c : FiniteChartCode) (m : MosaicMarks) : Prop :=
  MarksSeparate (mosaicRequests c.key.requests) m

variable {Ω : Type} [MeasurableSpace Ω]

/-- The relation `α Y + γ e + κ = 0` holds at the sample from some size on. -/
def Holds (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (α : F07.IntVec c.key.schema.first.length) (γ : F07.IntVec c.key.schema.chunks) (κ : ℤ) : Prop :=
  ∀ᶠ j in atTop, (∑ i, α i * P881.coordY p c z j i) + (∑ i, γ i * P881.coordE p c z j i) + κ = 0

/-- A dependent code has a nontrivial relation on all realizations. -/
theorem exists_relation (c : FiniteChartCode) (h : ¬ c.Independent) :
    ∃ (α : F07.IntVec c.key.schema.first.length) (γ : F07.IntVec c.key.schema.chunks) (κ : ℤ),
      (α ≠ 0 ∨ γ ≠ 0 ∨ κ ≠ 0) ∧ ∀ x P m, c.Realized x P m →
        (∑ i, α i * (chartCoordinates c.key x P m).Y i) +
          (∑ i, γ i * (chartCoordinates c.key x P m).e i) + κ = 0 := by
  unfold FiniteChartCode.Independent at h
  push Not at h
  obtain ⟨a, b, hab, hne⟩ := h
  refine ⟨fun i => a.compile.first (Pi.single i 1) - b.compile.first (Pi.single i 1),
    fun i => a.compile.discrepancy (Pi.single i 1) - b.compile.discrepancy (Pi.single i 1),
    a.compile.constant - b.compile.constant, ?_, fun x P m hx => ?_⟩
  · by_contra hn
    simp only [not_or, not_not] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    refine hne ?_
    have e1 : a.compile.first = b.compile.first :=
      P550.linear_eq_of_single _ _ fun i => sub_eq_zero.mp (congrFun h1 i)
    have e2 : a.compile.discrepancy = b.compile.discrepancy :=
      P550.linear_eq_of_single _ _ fun i => sub_eq_zero.mp (congrFun h2 i)
    have e3 := sub_eq_zero.mp h3
    cases ha : a.compile
    cases hb : b.compile
    simp_all only
  · have H := hab x P m hx
    rw [← S12.compile_eval, ← S12.compile_eval] at H
    simp only [S12.IntegerRow.eval] at H
    rw [P881.linear_sum a.compile.first, P881.linear_sum b.compile.first,
      P881.linear_sum a.compile.discrepancy, P881.linear_sum b.compile.discrepancy] at H
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith

/-- Dependent codes with the property `R` are stable on a null set only. -/
def Null (R : FiniteChartCode → Prop) (p : PrimaryData Ω) : Prop :=
  ∀ c : FiniteChartCode, R c → ¬ c.Independent → ∀ bound,
    (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) = 0

/-- Separate marks: no relation; tied marks: positive mass gives independence. -/
theorem null_of (R : FiniteChartCode → Prop) (p : PrimaryData Ω)
    (h1 : ∀ c, R c → ∀ bound, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      Separate c z.2 → ∀ α γ κ, α ≠ 0 → ¬ Holds p c z α γ κ)
    (h2 : ∀ c, R c → ∀ bound, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      ∀ γ κ, γ ≠ 0 → ¬ Holds p c z 0 γ κ)
    (h3 : ∀ c, R c → ∀ bound, (p.law.prod mosaicMarkLaw)
      {z | z ∈ stableChartEvent p c bound ∧ ¬ Separate c z.2} ≠ 0 → c.Independent) :
    Null R p := by
  intro c hc hn bound
  have ht : ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      ¬ (z ∈ stableChartEvent p c bound ∧ ¬ Separate c z.2) := by
    refine measure_eq_zero_iff_ae_notMem.mp ?_
    by_contra h0
    exact hn (h3 c hc bound h0)
  obtain ⟨α, γ, κ, h0, hr⟩ := exists_relation c hn
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [h1 c hc bound, h2 c hc bound, ht] with z h1 h2 ht hz
  have hs : Separate c z.2 := by
    by_contra hs
    exact ht ⟨hz, hs⟩
  have hh : Holds p c z α γ κ := by
    have hz' : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := hz
    exact hz'.mono fun j hj => hr _ _ _ hj.2
  by_cases hα : α = 0
  · subst hα
    by_cases hγ : γ = 0
    · subst hγ
      obtain ⟨j, hj⟩ := hh.exists
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hj
      simp_all
    · exact h2 hz γ κ hγ hh
  · exact h1 hz hs α γ κ hα hh

/-- Schedule and marks of an incoming support stay, up to a null set. -/
theorem independent_support {p : PrimaryData Ω} {R : FiniteChartCode → Prop} (hN : Null R p) :
    ∀ᵐ ω ∂p.law, ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      P550.SupportedCharts p b ω R → P550.SupportedCharts p b ω fun c => R c ∧ c.Independent := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have H : ∀ (c : FiniteChartCode) (bound : ℕ), ∀ᵐ ω ∂p.law, R c → ¬ c.Independent →
      mosaicMarkLaw {m | (ω, m) ∈ stableChartEvent p c bound} = 0 := by
    intro c bound
    by_cases hc : R c ∧ ¬ c.Independent
    · filter_upwards [Measure.ae_ae_of_ae_prod
        (measure_eq_zero_iff_ae_notMem.mp (hN c hc.1 hc.2 bound))] with ω hω _ _
      exact measure_eq_zero_iff_ae_notMem.mpr hω
    · exact .of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [ae_all_iff.mpr fun c => ae_all_iff.mpr (H c)] with ω hω B b hs
  obtain ⟨h, E, hE, hpos, hc⟩ := hs
  set N := {m | ∃ c : FiniteChartCode, ∃ bound, (R c ∧ ¬ c.Independent) ∧
    (ω, m) ∈ stableChartEvent p c bound}
  have h0 : mosaicMarkLaw N = 0 := by
    refine measure_mono_null (t := ⋃ c : FiniteChartCode, ⋃ bound : ℕ,
      {m | (R c ∧ ¬ c.Independent) ∧ (ω, m) ∈ stableChartEvent p c bound})
      (fun m ⟨c, n, hm⟩ => mem_iUnion₂.mpr ⟨c, n, hm⟩)
      (measure_iUnion_null fun c => measure_iUnion_null fun n => ?_)
    by_cases hc : R c ∧ ¬ c.Independent
    · exact measure_mono_null (fun m hm => hm.2) (hω c n hc.1 hc.2)
    · exact measure_mono_null (fun m hm => hc hm.1) measure_empty
  have hT : mosaicMarkLaw (toMeasurable mosaicMarkLaw N) = 0 := by rw [measure_toMeasurable, h0]
  refine ⟨h, E \ toMeasurable mosaicMarkLaw N, hE.diff (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · unfold S12.positiveChartSupport
    rw [measure_sdiff_null hT]
    exact hpos
  · intro m hm
    obtain ⟨c, hr, h1, h2, h3⟩ := hc m hm.1
    refine ⟨c, ⟨hr, ?_⟩, h1, h2, h3⟩
    by_contra hn
    refine hm.2 (subset_toMeasurable _ _ ⟨c, m.2.sum, ⟨hr, hn⟩, ?_⟩)
    exact h3.mono fun j hj => ⟨⟨hj.2.2.1.1.1, fun i hi => List.le_sum_of_mem hi⟩, hj.2.2.1⟩

#print axioms exists_relation
#print axioms null_of
#print axioms independent_support

end CriticalFK.P867
