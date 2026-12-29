import CriticalFK.P558Plan
import CriticalFK.P505Readout

/-! The birth events of `P558.Gap4` are Borel: at a fixed map and flag the caller is a
measurable function of the tape (P505), and it does not read the area marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P945
open I01 P505

/-- What a birth event reads from the caller found at an address. -/
def isBirth {n : ℕ+} {M : ST1.Decorated n} (k : ℕ) (o : Option (FanCaller M)) : Prop :=
  (∃ c, o = some c ∧ c.fresh = true ∧ 0 < c.disk.filling.1) ∧
    Encodable.encode ((o.map (·.disk.key)).getD [2]) = k

def birthTest (q k : ℕ) (x : PalmSample) : Prop := isBirth k (finiteCaller x (addressAt q))

theorem birthTest_iff (q k : ℕ) (x : PalmSample) :
    birthTest q k x ↔ (freshAt q x ∧ birthKeyAt q x = k) := Iff.rfl

theorem birthTest_marks {j : ℕ} {M : ST1.F (ST4.size j)}
    (m m' : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)
    (t : ST1.Flag (ST4.size j)) (q k : ℕ) :
    birthTest q k ⟨j,(⟨M,m⟩,u),t⟩ = birthTest q k ⟨j,(⟨M,m'⟩,u),t⟩ := by
  exact congrArg (isBirth k) (finiteCaller_marks m m' u t (addressAt q))

theorem Gap4_of : P558.Gap4 := by
  intro q k
  change MeasurableSet {x : PalmSample | birthTest q k x}
  rw [measurableSet_setOfPred]
  apply P191.measurable_sigma_out
  intro j
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size j) × Seeds → Prop := fun p =>
    birthTest q k ⟨j,(⟨p.1,ST1.cornerMarks _⟩,p.2),t⟩
  have hm : Measurable f := measurable_from_prod_countable_right fun M =>
    (measurable_of_countable (isBirth k)).comp
      (finiteCaller_measurable ⟨M,ST1.cornerMarks _⟩ t (addressAt q))
  convert hm.comp (((sample_class_measurable _).comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  obtain ⟨⟨M,m⟩,u⟩ := x
  exact birthTest_marks m (ST1.cornerMarks _) u t q k

#print axioms Gap4_of
end CriticalFK.P945
