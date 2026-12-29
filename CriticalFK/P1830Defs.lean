import CriticalFK.P1831Defs
import CriticalFK.P1832Start
import CriticalFK.P539Read
import CriticalFK.P493Matching

/-! P1830. Objects for `P1831.Gap5'`. Given the bare map the central flag is drawn with the normalized weights `weightAt`, the signs
are fair coins and the pool is free: the mean of a test G of the history is then `sampler`, a function of the bare map alone. The weight is
the same for all counted flags of one loop, so the marked link is uniform on its loop (`linkMean`, `sampler_loops`). In the
limit `sampler` becomes `limitSampler`: the central loop l is drawn from the loops of the label with chances q, its blue side is given by a
colour bit c, the signs are fair coins again, and the place of the marked link has a law m on l (its normalized length). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1830
open I01 P704

/-! One bare map. -/

/-- The loops of a bare map. -/
abbrev Loops (b : Bare) := ST1.Interface (ST1.representative b.2.1).1.val (ST1.representative b.2.1).2

/-- The loop i in the uniformized sphere. -/
def ringAt (b : Bare) (i : Loops b) : ST3.Loop :=
  ST3.loopOf (P266.ring (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 b.2.2 i)

/-- The blue side of the loop i in the uniformized sphere. -/
def blueAt (b : Bare) (i : Loops b) : Set ST1.Sphere :=
  ST4.uniformization (ST1.representative b.2.1).1 b.2.2 '' S03.blueSide (ST1.representative b.2.1) i

def areaAt (b : Bare) : ST1.AreaMeasure := ST4.embeddedArea (ST1.representative b.2.1).1 b.2.2

def loopsAt (b : Bare) : ST3.LoopCollection :=
  ST4.loopCollection (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 b.2.2

/-- The loop through the flag t. -/
def loopThrough (b : Bare) (t : ST1.Flag (ST4.size b.1)) : Loops b :=
  (ST1.interfaceGraph (ST1.representative b.2.1).1.val (ST1.representative b.2.1).2).connectedComponentMk t

/-- The bare map with the central flag t and the tape u. -/
def palmAt (b : Bare) (t : ST1.Flag (ST4.size b.1)) (u : Seeds) : PalmSample := ⟨b.1,((b.2,u),t)⟩

/-- The weight does not read the tape. -/
def weightAt (P : ℝ) (b : Bare) (t : ST1.Flag (ST4.size b.1)) : ℝ≥0∞ := palmWeight P (palmAt b t fun _ => 0)

def massAt (P : ℝ) (b : Bare) : ℝ≥0∞ := ∑ t, weightAt P b t

/-- The chance that the loop i is the central one, given the bare map. -/
def chanceAt (P : ℝ) (b : Bare) (i : Loops b) : ℝ :=
  ((∑ t with loopThrough b t = i, weightAt P b t) / massAt P b).toReal

/-- The loops with sign s, if the coins σ give the signs. -/
def signedAt (b : Bare) (σ : ℕ → Bool) (s : Bool) : ST3.LoopCollection :=
  let y : FiniteSample b.1 := (b.2,fun _ => 0)
  let m : Multiset ST3.NonconstantLoop := (Finset.univ.filter fun c : Loops b =>
    σ (physicalLoopKey (ST1.representative b.2.1) c.out) = s).val.filterMap fun c => simpleLoop (finiteTrace y c)
  { multiplicity := fun a => m.count a
    locallyFinite := fun ε _ => m.toFinset.finite_toSet.subset fun a h => by
      simpa only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.count_ne_zero] using h.2 }

/-- The history with coins σ and pool p in the place of the tape. -/
def freeHistory (P : ℝ) (b : Bare) (t : ST1.Flag (ST4.size b.1)) (σ : ℕ → Bool) (p : Pool) : History :=
  let M := ST1.representative b.2.1
  let y : FiniteSample b.1 := (b.2,fun _ => 0)
  let area := areaOf (ST4.pushedArea M.1 b.2.2)
  (((area,area.toFiniteMeasure.restrict (blueAt b (loopThrough b t))),
    ((simpleLoop (finiteTrace y (loopThrough b t))).elim (ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _))) (·.val),
      (signedAt b σ true,signedAt b σ false))),
    (pairAreaUnit P * (2 * (b.1 + 1) : ℝ),p))

theorem history_eq (P : ℝ) (z : PalmSample) (e : Pool) :
    history P z e = freeHistory P (bareOf z) z.2.2 (fun i => loopSign z.2.1.2 i) (poolOf z e) := rfl

def coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => S08.fairSide

/-- The place of the flag t in the uniformized sphere (`P1831.startPoint`). -/
def startAt (b : Bare) (t : ST1.Flag (ST4.size b.1)) : ST1.Sphere :=
  ST4.uniformization (ST1.representative b.2.1).1 b.2.2
    (ST1.flagInclusion (ST1.representative b.2.1).1.val t (ST1.triangleCorner 0))

theorem history_eq' (P : ℝ) (z : PalmSample) (e : Pool) : P1831.history P z e =
    (freeHistory P (bareOf z) z.2.2 (fun i => loopSign z.2.1.2 i) (poolOf z e),startAt (bareOf z) z.2.2) := rfl

/-- The mean of the test G, given the bare map. -/
def sampler (P : ℝ) (G : P1831.History → ℝ) (b : Bare) : ℝ :=
  ((massAt P b).toReal)⁻¹ * ∑ t, (weightAt P b t).toReal *
    ∫ p, G (freeHistory P b t p.1 p.2,startAt b t) ∂coins.prod poolLaw

/-- The counted flags of the loop i: one for every link of i. -/
def linksOf (b : Bare) (i : Loops b) : Finset (ST1.Flag (ST4.size b.1)) :=
  Finset.univ.filter fun t => loopThrough b t = i ∧ t.2 = false

/-- The mean of f over the places of the links of the loop i. -/
def linkMean (b : Bare) (i : Loops b) (f : ST1.Sphere → ℝ) : ℝ :=
  ((linksOf b i).card : ℝ)⁻¹ * ∑ t ∈ linksOf b i, f (startAt b t)

/-! The limit. -/

/-- The occurrences of Γ whose coin shows s; the coins are numbered by the fixed enumeration of the occurrences. -/
def thin (Γ : ST3.LoopCollection) (σ : ℕ → Bool) (s : Bool) : ST3.LoopCollection where
  multiplicity a := Nat.card {i : ST3.Occurrence Γ // i.val.1 = a ∧ σ (P493.occurrenceIndex i) = s}
  locallyFinite ε hε := (Γ.locallyFinite ε hε).subset fun a h => ⟨h.1, fun h0 => h.2 (by
    have : IsEmpty {i : ST3.Occurrence Γ // i.val.1 = a ∧ σ (P493.occurrenceIndex i) = s} :=
      ⟨fun i => by have := i.1.2; rw [i.2.1, h0] at this; exact Nat.not_lt_zero _ this⟩
    exact Nat.card_of_isEmpty)⟩

/-- The history in the limit, if l is the central loop and `sideDomain l s` its blue side. -/
def limitHistory (v : Label) (l : ST3.Loop) (s : Bool) (σ : ℕ → Bool) (p : Pool) : History :=
  (((v.1.1.1.2,(v.1.1.1.2 : ProbabilityMeasure ST1.Sphere).toFiniteMeasure.restrict (S08.sideDomain l s)),
    (l,(thin v.1.1.2 σ true,thin v.1.1.2 σ false))),(Real.exp (2 * v.1.2),p))

/-- The n-th loop of the label is central with chance q; m is the law of the place of the marked link on it. -/
def limitTerm (G : P1831.History → ℝ) (q : Label × ST3.Loop → ℝ) (c : Label × ST3.Loop → Bool)
    (m : Kernel (Label × ST3.Loop) ST1.Sphere) (v : Label) (n : ℕ) : ℝ :=
  if S07.loopEnumerator v.1.1.2 n ≠ none then
    q (v,P493.enumLoop v.1.1.2 n) * ∫ p, ∫ w,
      G (limitHistory v (P493.enumLoop v.1.1.2 n) (c (v,P493.enumLoop v.1.1.2 n)) p.1 p.2,w)
        ∂m (v,P493.enumLoop v.1.1.2 n) ∂coins.prod poolLaw
  else 0

def limitSampler (G : P1831.History → ℝ) (q : Label × ST3.Loop → ℝ) (c : Label × ST3.Loop → Bool)
    (m : Kernel (Label × ST3.Loop) ST1.Sphere) (v : Label) : ℝ := ∑' n, limitTerm G q c m v n

/-! Convergence of one sequence of bare maps to one label. -/

/-- The loops of the label are simple, disjoint, without area, and none runs through ∞. -/
structure GoodLabel (v : Label) : Prop where
  disjoint : v.1.1.2.IsSimpleDisjoint
  planar : ∀ i : ST3.Occurrence v.1.1.2, (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop i).trace
  null : ∀ i : ST3.Occurrence v.1.1.2, (v.1.1.1.2 : Measure ST1.Sphere) (ST3.occurrenceLoop i).trace = 0

/-- Along every subsequence: if finite loops converge to a loop l of the label, their chances converge to q l. -/
def ChancesTo (P : ℕ → ℝ) (b : ℕ → Bare) (v : Label) (q : Label × ST3.Loop → ℝ) : Prop :=
  ∀ (i : ST3.Occurrence v.1.1.2) (r : ℕ → ℕ), StrictMono r → ∀ e : ∀ j, Loops (b (r j)),
    Tendsto (fun j => ringAt (b (r j)) (e j)) atTop (𝓝 (ST3.occurrenceLoop i)) →
    Tendsto (fun j => chanceAt (P (r j)) (b (r j)) (e j)) atTop (𝓝 (q (v,ST3.occurrenceLoop i)))

/-- The same for the blue side: it is the side c l from some index on. -/
def BlueTo (b : ℕ → Bare) (v : Label) (c : Label × ST3.Loop → Bool) : Prop :=
  ∀ (i : ST3.Occurrence v.1.1.2) (r : ℕ → ℕ), StrictMono r → ∀ e : ∀ j, Loops (b (r j)),
    Tendsto (fun j => ringAt (b (r j)) (e j)) atTop (𝓝 (ST3.occurrenceLoop i)) →
    ∀ᶠ j in atTop, blueAt (b (r j)) (e j) = S08.sideDomain (ringAt (b (r j)) (e j)) (c (v,ST3.occurrenceLoop i))

/-- The links of finite loops which converge to a loop l of the label with positive chance q are spread like m (v,l). -/
def LinksTo (b : ℕ → Bare) (v : Label) (q : Label × ST3.Loop → ℝ) (m : Kernel (Label × ST3.Loop) ST1.Sphere) : Prop :=
  ∀ i : ST3.Occurrence v.1.1.2, 0 < q (v,ST3.occurrenceLoop i) → ∀ r : ℕ → ℕ, StrictMono r → ∀ e : ∀ j, Loops (b (r j)),
    Tendsto (fun j => ringAt (b (r j)) (e j)) atTop (𝓝 (ST3.occurrenceLoop i)) →
    ∀ f : ST1.Sphere → ℝ, Continuous f →
      Tendsto (fun j => linkMean (b (r j)) (e j) f) atTop (𝓝 (∫ w, f w ∂m (v,ST3.occurrenceLoop i)))

/-- Area, loops and total mass converge to those of the label. -/
structure Approach (P : ℕ → ℝ) (b : ℕ → Bare) (v : Label) : Prop where
  area : Tendsto (fun j => areaAt (b j)) atTop (𝓝 v.1.1.1.2)
  loops : Tendsto (fun j => loopsAt (b j)) atTop (𝓝 v.1.1.2)
  size : Tendsto (fun j => pairAreaUnit (P j) * (2 * ((b j).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * v.1.2)))

/-- The chances of the loops of the label. -/
def IsChance (v : Label) (q : Label × ST3.Loop → ℝ) : Prop :=
  HasSum (fun i : ST3.Occurrence v.1.1.2 => q (v,ST3.occurrenceLoop i)) 1

theorem ChancesTo.sub {P : ℕ → ℝ} {b : ℕ → Bare} {v : Label} {q : Label × ST3.Loop → ℝ} (h : ChancesTo P b v q) {s : ℕ → ℕ}
    (hs : StrictMono s) : ChancesTo (P ∘ s) (b ∘ s) v q :=
  fun i r hr e he => h i (s ∘ r) (hs.comp hr) e he

theorem BlueTo.sub {b : ℕ → Bare} {v : Label} {c : Label × ST3.Loop → Bool} (h : BlueTo b v c) {s : ℕ → ℕ}
    (hs : StrictMono s) : BlueTo (b ∘ s) v c :=
  fun i r hr e he => h i (s ∘ r) (hs.comp hr) e he

theorem LinksTo.sub {b : ℕ → Bare} {v : Label} {q : Label × ST3.Loop → ℝ} {m : Kernel (Label × ST3.Loop) ST1.Sphere}
    (h : LinksTo b v q m) {s : ℕ → ℕ} (hs : StrictMono s) : LinksTo (b ∘ s) v q m :=
  fun i hi r hr e he => h i hi (s ∘ r) (hs.comp hr) e he

theorem Approach.sub {P : ℕ → ℝ} {b : ℕ → Bare} {v : Label} (h : Approach P b v) {s : ℕ → ℕ} (hs : StrictMono s) :
    Approach (P ∘ s) (b ∘ s) v :=
  ⟨h.area.comp hs.tendsto_atTop, h.loops.comp hs.tendsto_atTop, h.size.comp hs.tendsto_atTop⟩

/-- Every subsequence of the stages has a further one along which Q holds for almost every sample. -/
def Along {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (Q : (ℕ → ℕ) → Ω → Prop) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂x.primary.law, Q (r ∘ s) ω

theorem Along.and {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {Q R : (ℕ → ℕ) → Ω → Prop} (hQ : Along x Q)
    (hR : Along x R) (h : ∀ r s ω, StrictMono s → Q r ω → Q (r ∘ s) ω) : Along x fun r ω => Q r ω ∧ R r ω := by
  intro r hr
  obtain ⟨s, hs, h1⟩ := hQ r hr
  obtain ⟨t, ht, h2⟩ := hR (r ∘ s) (hr.comp hs)
  exact ⟨s ∘ t, hs.comp ht, by filter_upwards [h1, h2] with ω a b using ⟨h _ t ω ht a, b⟩⟩

end CriticalFK.P1830
