import CriticalFK.P564DiskCode
import CriticalFK.K20Tapes
import CriticalFK.P564Entries
import CriticalFK.I01StatementsCoupling
import CriticalFK.I01TopActual7

/-! Kept tapes, entry data and entry tapes at finite sizes are Borel. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P564
open I01

/-- Composition with the inner map given, so that the outer map is not unfolded. -/
theorem comp_at {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {g : B → C} (hg : Measurable g) (f : A → B) (hf : Measurable f) :
    Measurable fun x => g (f x) := hg.comp hf

/-- The tape inside of one disk of a map, or unused seeds with given names. -/
def readTape (name : SeedKey → List ℕ × ℕ) (d : DiskCode) (u : Seeds) : Seeds :=
  match d with
  | ⟨_,_,none⟩ => fun q => augmentationSeed u (name q).1 (name q).2
  | ⟨_,M,some D⟩ => match joinedDisk D.filling.2 with
    | none => fun q => augmentationSeed u (name q).1 (name q).2
    | some J => localizedDiskSeeds (corner M,u) D J

theorem getD_measurable {A : Type*} (o : Option A) (f : A → Seeds → ℝ) (g : Seeds → ℝ)
    (hf : ∀ a, Measurable (f a)) (hg : Measurable g) :
    Measurable fun u => (o.map fun a => f a u).getD (g u) := by
  cases o with
  | none => exact hg
  | some a => exact hf a

theorem localized_measurable {k : ℕ} (M : ST1.F (ST4.size k))
    (D : EmbeddedDisk (ST1.representative M)) (J : JoinedDisk D.filling.1 D.filling.2) :
    Measurable fun u : Seeds => localizedDiskSeeds (k := k) (corner M,u) D J := by
  refine measurable_pi_iff.2 fun q => ?_
  have hf : Measurable fun u : Seeds => augmentationSeed u
      [Encodable.encode D.key,q.1.val,Encodable.encode q.2.1] q.2.2 := measurable_pi_apply _
  simp only [localizedDiskSeeds]
  split
  · split
    · exact hf
    · exact getD_measurable _ (fun l u => u (0,[],l)) _ (fun l => measurable_pi_apply _) hf
  · split
    · exact getD_measurable _ (fun b u => u (q.1,b,q.2.2)) _ (fun l => measurable_pi_apply _) hf
    · exact hf

theorem readTape_measurable (name : SeedKey → List ℕ × ℕ) (d : DiskCode) :
    Measurable (readTape name d) := by
  have hu : Measurable fun u : Seeds => fun q : SeedKey =>
      augmentationSeed u (name q).1 (name q).2 :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  obtain ⟨k,M,o⟩ := d
  cases o with
  | none => exact hu
  | some D =>
    unfold readTape
    dsimp only
    split
    · exact hu
    · exact localized_measurable M D _

theorem tape_measurable : Measurable fun x : PalmSample => x.2.1.2 := by
  apply P191.measurable_sigma_out
  intro k
  exact measurable_snd.comp measurable_fst

theorem readAt_measurable (name : SeedKey → List ℕ × ℕ) {g : PalmSample × MosaicMarks → DiskCode}
    (hg : Measurable g) : Measurable fun z => readTape name (g z) z.1.2.1.2 :=
  measurable_varying (f := fun (z : PalmSample × MosaicMarks) d => readTape name d z.1.2.1.2)
    (fun d => (readTape_measurable name d).comp (tape_measurable.comp measurable_fst)) hg

/-- The private tapes before the head of the central ring is shown. -/
theorem plain_measurable (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => P2243.plainSeeds c b z.1 P z.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  let name : SeedKey → List ℕ × ℕ := fun q => ([Encodable.encode c,b.val,i,q.1.val,Encodable.encode q.2.1],q.2.2)
  convert readAt_measurable name (blockCode_measurable c b P i) using 1
  funext z
  simp only [P2243.plainSeeds, codeOf]
  cases actualBlockDisk c b z.1 P z.2 i with
  | none => rfl
  | some D =>
    simp only [readTape]
    cases joinedDisk D.filling.2 <;> rfl

/-- The private tapes of a block are measurable. -/
theorem seeds_measurable (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => actualBlockSeeds c b z.1 P z.2 :=
  K20.seeds_measurable c b P (plain_measurable c b P)
    ((measurable_pi_apply b).comp (measurable_fst.comp (rawChartKey_measurable c P))) (K20.head_measurable.comp measurable_fst)

section Actual
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {j : ℕ}

theorem blockTapes_measurable (hp : Measurable (p.finite j)) (c : FiniteChartCode) :
    Measurable (blockTapes p c j) :=
  measurable_pi_iff.2 fun b => (seeds_measurable c b (p.scale j)).comp ((hp.comp measurable_fst).prodMk measurable_snd)

/-- The filling of a coded disk. -/
def codeFilling (d : DiskCode) : S08.Filling := (d.2.2.map (·.filling)).getD ⟨0,S03.pointDisk⟩

theorem tapeOfEntry_measurable (hp : Measurable (p.finite j)) (c : FiniteChartCode) :
    Measurable (tapeOfEntry p c j) := by
  have hm : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  refine measurable_pi_iff.2 fun i => ?_
  let name : SeedKey → List ℕ × ℕ := fun q =>
    ([Encodable.encode c,c.blocks,i,q.1.val,Encodable.encode q.2.1],q.2.2)
  have hcode := nuisanceCode_measurable c (p.scale j) i
  have h1 := (((measurable_of_countable codeFilling).comp hcode).prodMk
    (readAt_measurable name hcode)).comp hm
  convert h1 using 1
  funext z
  simp only [Function.comp_apply, tapeOfEntry, entryAt, codeOf]
  cases nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i with
  | none => rfl
  | some d =>
    refine Prod.ext rfl ?_
    simp only [Option.map_some, readTape]
    cases joinedDisk d.disk.filling.2 <;> rfl

theorem finiteRest_measurable (hcb : ChartCutBorel) (hp : Measurable (p.finite j))
    (c : FiniteChartCode) : Measurable (finiteRest p c j) := by
  have hm : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have h1 := comp_at (hcb c (p.scale j)) (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) hm
  have h2 : Measurable fun e : ChartCut c => (outsideOf c e).2 :=
    measurable_snd.comp (measurable_outsideOf c)
  have h3 := comp_at h2 (fun z : Ω × MosaicMarks =>
    finiteChartCut c (p.finite j z.1) (p.scale j) z.2) h1
  exact h3

theorem headerAt_measurable (hcb : ChartCutBorel) (hp : Measurable (p.finite j))
    (c : FiniteChartCode) : Measurable (headerAt p c j) := by
  have hm : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  have hr := finiteRest_measurable hcb hp c
  refine ((measurable_fst.comp hr).prodMk
    (measurable_fst.comp (measurable_snd.comp hr))).prodMk (measurable_pi_iff.2 fun i => ?_)
  have h1 := ((measurable_of_countable fun d : DiskCode => d.2.2.map (·.filling.1)).comp
    (nuisanceCode_measurable c (p.scale j) i)).comp hm
  convert h1 using 1
  funext z
  simp only [Function.comp_apply, codeOf, entryAt, Option.map_map]
  rfl

end Actual

#print axioms blockTapes_measurable
#print axioms tapeOfEntry_measurable
#print axioms headerAt_measurable
end CriticalFK.P564
