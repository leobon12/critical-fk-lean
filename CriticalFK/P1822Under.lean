import CriticalFK.P1822Defs
import CriticalFK.P963
import CriticalFK.P1651Key
import CriticalFK.P505Marks

/-! P1822: whether a caller of the tree lies below an entry of a chart is a Borel property of the marked map and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1822
open I01 P564 P551

/-- Descend from a caller of a named map, with the tape u. -/
def descendCode (a : S12.Address) (o : Option CallerCode) (u : Seeds) : Option CallerCode :=
  o.bind fun d => (P505.descendTape (k := d.1) ⟨d.2.1,ST1.cornerMarks _⟩ a d.2.2 u).map fun e => ⟨d.1,d.2.1,e⟩

theorem descendCode_measurable (a : S12.Address) (o : Option CallerCode) : Measurable (descendCode a o) := by
  rcases o with _ | ⟨k,M,d⟩
  · exact measurable_const
  · letI : MeasurableSpace (Option (FanCaller (ST1.representative M))) := ⊤
    have h := P505.descendCaller_measurable (k := k) ⟨M,ST1.cornerMarks _⟩ a d
    refine Measurable.comp (g := fun e : Option (FanCaller (ST1.representative M)) => e.map fun e => (⟨k,M,e⟩ : CallerCode)) measurable_from_top h

/-- The caller of the tree with the name of its map. -/
def treeCode (e : S12.Address) (x : PalmSample) : Option CallerCode := (finiteCaller x e).map fun d => ⟨x.1,x.2.1.1.1,d⟩

theorem treeCode_measurable (e : S12.Address) : Measurable (treeCode e) :=
  P1651.key_reader e e fun v : P1651.Key => (v.2.2.1.map fun d => (⟨v.1.1,v.1.2,d⟩ : CallerCode))

/-- Two callers of one map, the second with a strictly smaller disk. -/
def Smaller (q : Option CallerCode × Option CallerCode) : Prop :=
  ∃ (k : ℕ) (M : ST1.F (ST4.size k)) (d d' : FanCaller (ST1.representative M)),
    q.1 = some ⟨k,M,d⟩ ∧ q.2 = some ⟨k,M,d'⟩ ∧ range d'.disk.dart ⊂ range d.disk.dart

theorem under_code (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) (P : ℝ) (z : PalmSample × MosaicMarks) :
    Under c b i a z.1 P z.2 e ↔ Smaller (descendCode a (entryCode c P (some b) i z) z.1.2.1.2,treeCode e z.1) := by
  obtain ⟨⟨k,⟨⟨M,l⟩,u⟩,t⟩,m⟩ := z
  have h : descendCode a (entryCode c P (some b) i (⟨k,⟨⟨M,l⟩,u⟩,t⟩,m)) u =
      (entryAt c b i a ⟨k,⟨⟨M,l⟩,u⟩,t⟩ P m).map fun d => ⟨k,M,d⟩ := by
    unfold descendCode entryCode entryAt
    cases cutEntry c ⟨k,⟨⟨M,l⟩,u⟩,t⟩ P m (some b) i with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_some]
      exact congrArg (Option.map _) (P505.descendCaller_marks (ST1.cornerMarks _) l u a d)
  change _ ↔ Smaller (descendCode a (entryCode c P (some b) i (⟨k,⟨⟨M,l⟩,u⟩,t⟩,m)) u,_)
  rw [h]
  unfold Under Smaller treeCode
  constructor
  · rintro ⟨d,d',h1,h2,h3⟩
    exact ⟨k,M,d,d',by simp only [h1, Option.map_some],by simp only [h2, Option.map_some],h3⟩
  · rintro ⟨k',M',d,d',h1,h2,h3⟩
    obtain ⟨f,h4,h5⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨f',h6,h7⟩ := Option.map_eq_some_iff.1 h2
    cases h5
    cases h7
    exact ⟨f,f',h4,h6,h3⟩

theorem under_measurable (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => Under c b i a z.1 P z.2 e := by
  have h1 : Measurable fun z : PalmSample × MosaicMarks => descendCode a (entryCode c P (some b) i z) z.1.2.1.2 :=
    P564.measurable_varying (f := fun (z : PalmSample × MosaicMarks) o => descendCode a o z.1.2.1.2)
      (fun o => (descendCode_measurable a o).comp (tape_measurable.comp measurable_fst)) (P963.entryCode_measurable c P (some b) i)
  have h2 : Measurable fun z : PalmSample × MosaicMarks => treeCode e z.1 := (treeCode_measurable e).comp measurable_fst
  have h3 := (measurable_of_countable Smaller).comp (h1.prodMk h2)
  convert h3 using 1
  funext z
  exact propext (under_code c b i a e P z)

end CriticalFK.P1822
#print axioms CriticalFK.P1822.under_measurable
