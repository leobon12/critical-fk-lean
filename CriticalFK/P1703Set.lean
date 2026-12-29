import CriticalFK.P1667
import CriticalFK.P1668
import CriticalFK.P1670
import CriticalFK.P1671
import CriticalFK.P1672
import CriticalFK.P1673
import CriticalFK.P1637Bare
import IGBlueprint.Lib.N29_12FinSelect

/-! P1703: the conditions on the charts of an extraction, as an analytic set of pairs (reading, charts). The reading is the tree, all
finite maps and E without its marks. The Borel tests are those of P1667, P1668, P1670 to P1673. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1703
open I01 P557 P1641 S08

local instance : PolishSpace ST3.Loop := ST3.loop_polish

/-! Analytic sets, for every Polish topology with the given Borel sets. -/

def Ana {α : Type} [MeasurableSpace α] (s : Set α) : Prop :=
  ∀ τ : TopologicalSpace α, @PolishSpace α τ → @BorelSpace α τ _ → @AnalyticSet α τ s

section ana
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem Ana.of {s : Set α} (h : MeasurableSet s) : Ana s := fun _ _ _ => h.analyticSet
theorem Ana.of' {p : α → Prop} (h : Measurable p) : Ana {a | p a} := .of (measurableSet_setOfPred.2 h)

theorem Ana.iUnion {ι : Type} [Countable ι] {s : ι → Set α} (h : ∀ i, Ana (s i)) : Ana (⋃ i, s i) :=
  fun τ h1 h2 => AnalyticSet.iUnion fun i => h i τ h1 h2

theorem Ana.iInter {ι : Type} [Countable ι] [Nonempty ι] {s : ι → Set α} (h : ∀ i, Ana (s i)) : Ana (⋂ i, s i) :=
  fun τ h1 h2 => AnalyticSet.iInter fun i => h i τ h1 h2

theorem Ana.inter {s t : Set α} (h : Ana s) (h' : Ana t) : Ana (s ∩ t) := by
  rw [inter_eq_iInter]
  exact .iInter fun b => by cases b <;> assumption

theorem Ana.exists [StandardBorelSpace α] [StandardBorelSpace β] {S : Set (α × β)} (h : MeasurableSet S) :
    Ana {a | ∃ b, (a,b) ∈ S} := fun τ h1 h2 => by
  convert h.analyticSet_image (measurable_fst : Measurable (Prod.fst : α × β → α)) using 1
  ext a; simp
end ana

/-- "There is a matching" is analytic (the proof of `P1672.mat_umeasurable`). -/
theorem mat_ana {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {I : Type} [Finite I] {ε : ℝ} (hε : 0 < ε)
    {a : X → I → ST3.Loop} (ha : ∀ i, Measurable fun x => a x i) (p q : I → ℝ) {Γ : X → ST3.LoopCollection} (hΓ : Measurable Γ)
    {l : X → ST3.Loop → ℝ} (hl : Measurable fun z : X × ST3.Loop => l z.1 z.2) :
    Ana {x | P1672.Mat ε (a x) p q (Γ x) (l x)} := by
  have := Fintype.ofFinite I
  simp only [P1672.mat_iff hε]
  have e : {x | ∃ (A : Set I) (b : I → ST3.Loop), P1672.Clauses ε (a x) p q (Γ x) (l x) A b} =
      ⋃ A : Set I, {x | ∃ b : I → ST3.Loop, (x,b) ∈ {z : X × (I → ST3.Loop) |
        P1672.Clauses ε (a z.1) p q (Γ z.1) (l z.1) A z.2}} := by
    ext x; simp
  rw [e]
  refine .iUnion fun A => .exists (measurableSet_setOfPred.2 ?_)
  have hb (i : I) : Measurable fun z : X × (I → ST3.Loop) => z.2 i := (measurable_pi_apply i).comp measurable_snd
  have ha' (i : I) : Measurable fun z : X × (I → ST3.Loop) => a z.1 i := (ha i).comp measurable_fst
  have hl' (i : I) : Measurable fun z : X × (I → ST3.Loop) => l z.1 (z.2 i) := hl.comp (measurable_fst.prodMk (hb i))
  have hΓ' : Measurable fun z : X × (I → ST3.Loop) => Γ z.1 := hΓ.comp measurable_fst
  exact (P1672.close_measurable ha' p q hb hl' A).and ((P1672.small_measurable ε ha' A).and
    ((P1672.fiber_measurable hb hΓ' A).and (P1672.total_measurable ε hb hΓ' A)))

/-! The conditions. -/

/-- Tree, finite maps, E without its marks. -/
abbrev Reading := (S12.PrimaryInput × (ℕ → PalmSample)) × EmbeddedPart
abbrev ChartSeq := ℕ → Charts

instance reading_standard : StandardBorelSpace Reading := inferInstance

/-- The record of a reading and charts. -/
def recOf (z : Reading × ChartSeq) : Rec := (fun j => (z.1.1.2 j,z.2 j),((z.1.1.1,z.1.2),fun _ => 0))

theorem recOf_measurable : Measurable recOf :=
  (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp measurable_fst.fst.snd).prodMk
    ((measurable_pi_apply j).comp measurable_snd)).prodMk ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_const)

/-- The Borel conditions on a record: positivity from some size on, cells, moduli, observations, mesh, areas, marked loop. -/
structure Tests (P : ℕ → ℝ) (e : Rec) : Prop where
  positive : ∀ᶠ j in atTop, S09.PositivePlacement (P1671.sampleOf (e.1 j)) (place (e.1 j))
  cells : ∀ a (n : ℕ), ∀ᶠ j in atTop, NearB (1 / ((n : ℝ) + 1))
    (P591.placesOf (finitePrimaryCell (copy P 0).primary e j a)) (e.2.1.2.2 a)
  sweep : P1667.SweepB P e
  ends : P1667.EndB P e
  rings : P1668.MeshB P e
  cauchy : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1670.Clause P 0 h e m
  mesh : ∀ n : ℕ, ∀ᶠ j in atTop, P1671.Fine (1 / ((n : ℝ) + 1)) (cls (e.1 j).1) (P1671.mapAt (cls (e.1 j).1) (e.1 j))
  area : Tendsto (fun j => P1671.areaAt (e.1 j)) atTop (𝓝 e.2.1.2.1.1.1.1.1.2)
  loop : Tendsto (fun j => ST3.dLoop (ST3.loopOf (P1673.tour (e.1 j))) e.2.1.2.1.1.2.1) atTop (𝓝 0)
  sides : ∀ side : Bool, Tendsto (fun j => P1673.sideMass side (e.1 j)) atTop
    (𝓝 (S08.sideArea (e.2.1.2.1.1.1.1.1,e.2.1.2.1.1.2.1,side)))

theorem tests_measurable (P : ℕ → ℝ) : Measurable (Tests P) := by
  have := P12.loop_secondCountable
  have hs : Measurable fun e : Rec => e.2.1.2.1.1 := measurable_snd.fst.snd.fst.fst
  have h1 : Measurable fun e : Rec => ∀ᶠ j in atTop, S09.PositivePlacement (P1671.sampleOf (e.1 j)) (place (e.1 j)) :=
    eventually_measurable fun j => P1671.positive_measurable.comp (stage_measurable j)
  have h2 : Measurable fun e : Rec => ∀ a (n : ℕ), ∀ᶠ j in atTop, NearB (1 / ((n : ℝ) + 1))
      (P591.placesOf (finitePrimaryCell (copy P 0).primary e j a)) (e.2.1.2.2 a) :=
    Measurable.forall fun a => Measurable.forall fun n => eventually_measurable fun j =>
      nearB_measurable _ (finiteCell_places _ _ j a) (places_measurable a)
  have h6 : Measurable fun e : Rec => ∀ h, ∀ᵐ m ∂mosaicMarkLaw, P1670.Clause P 0 h e m :=
    Measurable.forall fun h => P1670.ae_clause_measurable P 0 h
  have h7 : Measurable fun e : Rec => ∀ n : ℕ, ∀ᶠ j in atTop,
      P1671.Fine (1 / ((n : ℝ) + 1)) (cls (e.1 j).1) (P1671.mapAt (cls (e.1 j).1) (e.1 j)) :=
    Measurable.forall fun n => eventually_measurable fun j => (P1671.fine_measurable _).comp (stage_measurable j)
  have h8 : Measurable fun e : Rec => Tendsto (fun j => P1671.areaAt (e.1 j)) atTop (𝓝 e.2.1.2.1.1.1.1.1.2) :=
    P1671.tendsto_measurable (fun j => P1671.areaAt_measurable.comp (stage_measurable j))
      ((continuous_snd : Continuous fun q : ST2.State => q.2).measurable.comp hs.fst.fst.fst)
  have h9 : Measurable fun e : Rec => Tendsto (fun j => ST3.dLoop (ST3.loopOf (P1673.tour (e.1 j))) e.2.1.2.1.1.2.1) atTop (𝓝 0) :=
    P1673.tendsto_measurable (g := fun _ => 0)
      (fun j => (P1673.loop_measurable.comp (stage_measurable j)).dist hs.snd.fst) measurable_const
  have h10 : Measurable fun e : Rec => ∀ side : Bool, Tendsto (fun j => P1673.sideMass side (e.1 j)) atTop
      (𝓝 (S08.sideArea (e.2.1.2.1.1.1.1.1,e.2.1.2.1.1.2.1,side))) :=
    Measurable.forall fun side => P1673.tendsto_measurable (fun j => (P1673.sideMass_measurable side).comp (stage_measurable j))
      (P170.measurable_sideArea.comp (hs.fst.fst.fst.prodMk (hs.snd.fst.prodMk measurable_const)))
  convert h1.and (h2.and ((P1667.sweepB_measurable P).and ((P1667.endB_measurable P).and ((P1668.meshB_measurable P).and
    (h6.and (h7.and (h8.and (h9.and h10)))))))) using 1
  funext e
  exact propext ⟨fun ⟨a,b,c,d,f,g,h,i,j,k⟩ => ⟨a,b,c,d,f,g,h,i,j,k⟩,fun ⟨a,b,c,d,f,g,h,i,j,k⟩ => ⟨a,b,c,d,f,g,h,i,j,k⟩⟩

/-- All conditions; L is a Borel reader of the length. -/
def Fit (P : ℕ → ℝ) (L : ST2.State × ST3.Loop → ℝ) (e : Rec) : Prop := Tests P e ∧ P1672.Good L e

theorem at_ana {L : ST2.State × ST3.Loop → ℝ} (hL : Measurable L) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Ana {z | P1672.At L ε n (recOf z)} := by
  have hn : Measurable fun z => (recOf z).1 n := (stage_measurable n).comp recOf_measurable
  have hs : Measurable fun z => P1672.sph (recOf z) := P1672.sph_measurable.comp recOf_measurable
  have e : {z | P1672.At L ε n (recOf z)} = ⋃ c : Cls, {z | cls ((recOf z).1 n).1 = c} ∩
      {z | P1672.Mat ε (fun i => P1672.lp c i ((recOf z).1 n)) (P1672.bl c) (P1672.rd c) (P1672.sph (recOf z)).1.2
        fun x => L ((P1672.sph (recOf z)).1.1,x)} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨c,h1,h2⟩ => by subst h1; exact h2⟩
  rw [e]
  refine .iUnion fun c => .inter (.of (recOf_measurable (P1672.cls_measurable n c))) (mat_ana hε
    (fun i => (P1672.lp_measurable c i).comp hn) _ _ hs.fst.snd ?_)
  exact hL.comp ((hs.comp measurable_fst).fst.fst.prodMk measurable_snd)

theorem good_ana {L : ST2.State × ST3.Loop → ℝ} (hL : Measurable L) : Ana {z | P1672.Good L (recOf z)} := by
  have e : {z | P1672.Good L (recOf z)} = (⋂ n, ⋃ c : {c : Cls // ∀ i, P1672.Par c i}, {z | cls ((recOf z).1 n).1 = c.1}) ∩
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, {z | N ≤ n → P1672.At L (1 / ((m : ℝ) + 1)) n (recOf z)} := by
    ext z
    simp only [P1672.Good, mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left' (forall_congr' fun n => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨c,h⟩ => ?_⟩)
    rw [h]; exact c.2
  rw [e]
  refine .inter (.iInter fun n => .iUnion fun c => .of (recOf_measurable (P1672.cls_measurable n c.1)))
    (.iInter fun m => .iUnion fun N => .iInter fun n => ?_)
  by_cases h : N ≤ n
  · simp only [h, true_imp_iff]
    exact at_ana hL (by positivity) n
  · simp only [h, false_imp_iff]
    exact .of MeasurableSet.univ

theorem fit_ana (P : ℕ → ℝ) {L : ST2.State × ST3.Loop → ℝ} (hL : Measurable L) : Ana {z | Fit P L (recOf z)} :=
  .inter (.of' ((tests_measurable P).comp recOf_measurable)) (good_ana hL)

end CriticalFK.P1703
