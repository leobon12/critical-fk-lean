import CriticalFK.P1764Good
import CriticalFK.P1764Values
import CriticalFK.P1641Frame
import CriticalFK.P1602Frame
import CriticalFK.P1600Read

/-! P1764: two good records with the same unmarked maps, the same tree and the same places of the cells in their charts have
the same profiles in these charts; the profiles are Borel functions of the record. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open I01 P557 P1641 P1374 ST1 P1704

/-- The unmarked maps of a record. -/
def bare (e : Rec) : ℕ → UnmarkedSample := fun j => forgetMarks (e.1 j).1

/-- What the profiles in the chart g read. -/
def seen (g : ReadChart) (e : Rec) : (ℕ → UnmarkedSample) × S12.PrimaryInput × Placements := (bare e, e.2.1.1, chartCells g e.2.1)

/-- The profiles of a record in the chart g, for the scales P. -/
def told (P : ℕ → ℝ) (T : CostUnits) (g : ReadChart) (e : Rec) : SurfaceProfiles := surfaceProfiles g (copy P 0) T e

/-- Two samples with the same unmarked map differ by the marks. -/
theorem marks_of {z z' : PalmSample} (h : forgetMarks z' = forgetMarks z) : ∃ m : Marks z, z' = remark z m := by
  obtain ⟨k, ⟨⟨c, m⟩, s⟩, t⟩ := z
  obtain ⟨k', ⟨⟨c', m'⟩, s'⟩, t'⟩ := z'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (eq_of_heq h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  exact ⟨m', rfl⟩

/-- The geometric facts do not read the marks. -/
theorem Geo.unmark {P : ℕ → ℝ} {z : ℕ → PalmSample} {m : ∀ j, Marks (z j)} {T : S12.PrimaryInput} {K : Places z}
    {C : S12.Address → Set ST1.Sphere} (g : Geo P (fun j => remark (z j) (m j)) T K C) : Geo P z T K C := by
  refine ⟨fun a ε hε => ?_, fun a ε hε v hv => ?_, fun ε hε => ⟨(g.ring ε hε).1, fun a => ?_⟩, g.flags, fun a ε hε => ?_, g.small⟩
  · obtain ⟨s, hs, h6⟩ := g.sweep a ε hε
    refine ⟨s, hs, h6.mono fun j hj l r k1 k2 => ?_⟩
    have := hj l r k1 fun i e a1 a2 a3 => k2 i e a1 a2 ((congrArg (·[i]?) (requestTrace_eq (z j) (m j) a)).symm.trans a3)
    have e := exploredCell_eq (z j) (m j) a l r
    change Small ε (K j '' exploredCell (remark (z j) (m j)) a l r) at this
    rwa [e] at this
  · obtain ⟨h0, t, ht, ht', h6⟩ := g.ending a ε hε v hv
    exact ⟨h0, t, ht, ht', h6.mono fun j hj l y k1 k2 => hj l y k1 ((requestState_eq (z j) (m j) a l).trans k2)⟩
  · obtain ⟨s, hs, h8⟩ := (g.ring ε hε).2 a
    exact ⟨s, hs, h8.mono fun j hj l y e k1 k2 => hj l y e ((requestState_eq (z j) (m j) a l).trans k1)
      ((congrArg (·[l]?) (requestTrace_eq (z j) (m j) a)).trans k2)⟩
  · exact (g.near a ε hε).mono fun j hj c hc => hj c ((finiteCaller_eq (z j) (m j) a).trans hc)

/-- The chart g of a record on the finite uniformized sphere. -/
theorem told_map (P : ℕ → ℝ) {g : ReadChart} (hg : g ≠ .finite) (e : Rec) (j : ℕ) (y) :
    surfaceMap g (copy P 0) e j (P539.unif (e.1 j).1 y) = gaugeMap g e.2.1.2.1.1.1 (spots e j y) := by
  unfold surfaceMap stageMap
  rw [ite_eq_right hg, coordinate_copy]
  rfl

theorem cells_closure {g g' : ReadChart} {v v' : SurfaceInput} (h : chartCells g v = chartCells g' v') (a : S12.Address) :
    closure (gaugeMap g v.2.1.1.1 '' cellOf (v.2.2 a)) = closure (gaugeMap g' v'.2.1.1.1 '' cellOf (v'.2.2 a)) := by
  rw [← cellOf_placesOf, ← cellOf_placesOf]
  exact congrArg cellOf (congrFun h a)

/-- **The profiles are a function of what is seen**, the same one for both charts. -/
theorem told_eq {P : ℕ → ℝ} {T : CostUnits} (hT : T.Positive) {g g' : ReadChart} (hg : g ≠ .finite) (hg' : g' ≠ .finite) {e e' : Rec}
    (F : Comb P (maps e) e.2.1.1) (G : Geo P (maps e) e.2.1.1 (spots e) (cells e))
    (G' : Geo P (maps e') e'.2.1.1 (spots e') (cells e')) (h : seen g e = seen g' e') : told P T g e = told P T g' e' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  choose m hm using fun j => marks_of (z := (e.1 j).1) (z' := (e'.1 j).1) (congrFun h1 j).symm
  obtain ⟨s', w'⟩ := e'
  obtain ⟨c, rfl⟩ : ∃ c : ℕ → Charts, s' = fun j => (remark (e.1 j).1 (m j), c j) :=
    ⟨fun j => (s' j).2, funext fun j => Prod.ext (hm j) rfl⟩
  have G2 : Geo P (maps e) e.2.1.1 (fun j => place (remark (e.1 j).1 (m j), c j)) (fun a => cellOf (w'.1.2.2 a)) := by
    have G2 := G'.unmark (z := maps e) (m := m)
    rw [show w'.1.1 = e.2.1.1 from h2.symm] at G2
    exact G2
  have key := fun ε hε => close F (G.gauge (gaugeMap g e.2.1.2.1.1.1)) (G2.gauge (gaugeMap g' w'.1.2.1.1.1)) (fun a => cells_closure h3 a) (ε := ε) hε
  exact (profiles_frames (z := maps e) (m := m) (f := surfaceMap g (copy P 0) e)
    (f' := surfaceMap g' (copy P 0) (fun j => (remark (e.1 j).1 (m j), c j), w')) (told_map P hg e) (told_map P hg' (fun j => (remark (e.1 j).1 (m j), c j), w')) hT key).symm

/-! Measurability. -/

theorem raw_measurable (P : ℕ → ℝ) (j : ℕ) : Measurable (rawStage (copy P 0) j) := by
  have hc := copy_charts P 0 j
  exact (finite_measurable j).prodMk ((hc.1.prodMk hc.2).prodMk
    (measurable_snd.fst.snd.fst.fst.prodMk measurable_snd.fst.snd.fst.snd))

theorem told_measurable (P : ℕ → ℝ) {T : CostUnits} (hT : T.Positive) (g : ReadChart) : Measurable (told P T g) := by
  have h : ∀ j a q k, Measurable (fun e => (P1600.read g T j (rawStage (copy P 0) j e) a q k).1) ∧
      Measurable (fun e => (P1600.read g T j (rawStage (copy P 0) j e) a q k).2) := fun j a q k =>
    ⟨(P1600.measurable_read g hT j a q k).1.comp (raw_measurable P j), (P1600.measurable_read g hT j a q k).2.comp (raw_measurable P j)⟩
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q => ((?_ : Measurable _).prodMk ?_).prodMk ((?_ : Measurable _).prodMk ?_)
  · exact Measurable.iSup fun k => Measurable.liminf fun j => (h j a q k).1
  · exact Measurable.iSup fun k => Measurable.limsup fun j => (h j a q k).1
  · exact Measurable.iSup fun k => Measurable.liminf fun j => (h j a q k).2
  · exact Measurable.iSup fun k => Measurable.limsup fun j => (h j a q k).2

theorem seen_measurable (g : ReadChart) : Measurable (seen g) :=
  (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (finite_measurable j)).prodMk
    (tree_measurable.prodMk ((P1602.chartCells_measurable g).comp measurable_snd.fst))

/-- The profiles of the record of a sample are the profiles of the sample. -/
theorem told_record {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (g : ReadChart) (ω : Ω) :
    told x.primary.scale T g (record x ω) = surfaceProfiles g x T ω := by
  have h : ∀ j, surfaceMap g (copy x.primary.scale 0) (record x ω) j = surfaceMap g x ω j := fun j => by
    unfold surfaceMap
    rw [coordinate_copy]
    exact congrArg (stageMap g (x.sphere ω).1) (homeo_pairOf _)
  unfold told surfaceProfiles
  rw [show surfaceMap g (copy x.primary.scale 0) (record x ω) = surfaceMap g x ω from funext h]
  rfl

end CriticalFK.P1764
