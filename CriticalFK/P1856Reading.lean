import CriticalFK.P1856Cost

/-! P1856: the reading Φ of raw blocks. The slot (m, l, r) holds, for m = (n, h, q, k): r = 0, 1 the least cost of the test q with buffer 4k+3 among
all scenes which data and places do not exclude (`Candidates`), in the unit number l; r = 2 the mark 1, if the costs of all these scenes agree up to a change
of the buffer. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

/-- The closed region of the test q with buffer number k, in the plane. -/
def Zone (q k : ℕ) : Set ℂ := pt ⁻¹' closure (tests q k).confinement

/-- Test number, hint, spatial test, buffer. -/
def code (n h q k : ℕ) : ℕ := Nat.pair (Nat.pair n h) (Nat.pair q k)

def codeN (m : ℕ) : ℕ := m.unpair.1.unpair.1
def codeH (m : ℕ) : ℕ := m.unpair.1.unpair.2
def codeQ (m : ℕ) : ℕ := m.unpair.2.unpair.1
def codeK (m : ℕ) : ℕ := m.unpair.2.unpair.2

@[simp] theorem codeN_code (n h q k : ℕ) : codeN (code n h q k) = n := by simp [codeN, code]
@[simp] theorem codeH_code (n h q k : ℕ) : codeH (code n h q k) = h := by simp [codeH, code]
@[simp] theorem codeQ_code (n h q k : ℕ) : codeQ (code n h q k) = q := by simp [codeQ, code]
@[simp] theorem codeK_code (n h q k : ℕ) : codeK (code n h q k) = k := by simp [codeK, code]

/-- The scenes which data and places do not exclude. -/
def Candidates (n q k : ℕ) (d : Data) (Λ : List Entry) : Set Scene := {S | S.Certified (1 / ((n : ℝ) + 1)) (Zone q k) Λ d}

/-- All candidates have nearly the same costs. -/
def Settled (n q k : ℕ) (d : Data) (Λ : List Entry) : Prop :=
  ∀ S ∈ Candidates n q k d Λ, ∀ S' ∈ Candidates n q k d Λ, ∀ e, S.cost e q (2*k+1) ≤ S'.cost e q (4*k+3)

/-- The number in the slot (m, l, r). -/
def entryOf (u : (ℕ → ℝ) × (ℕ → ℝ)) (m l r : ℕ) (d : Data) (Λ : List Entry) : ℝ≥0∞ :=
  if r = 2 then (if Settled (codeN m) (codeQ m) (codeK m) d Λ then 1 else 0)
  else (⨅ S ∈ Candidates (codeN m) (codeQ m) (codeK m) d Λ, S.cost (r == 1) (codeQ m) (4 * codeK m + 3)) /
    ENNReal.ofReal (if r = 1 then u.2 l else u.1 l)

/-- The reading of a raw block with its tapes, without types. -/
def readBlock (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) (u : (ℕ → ℝ) × (ℕ → ℝ)) (v : Data × BlockSeeds) (i : ℕ) : ℝ≥0∞ :=
  entryOf u i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2 v.1 (rule (codeN i.unpair.1) (codeH i.unpair.1) v)

/-- The raw block without types. -/
def untyped (c : FiniteChartCode) (b : Fin c.blocks) (v : BlockAtom c b × BlockSeeds) : Data × BlockSeeds :=
  ((localNumber ⟨c,b⟩,flat v.1),v.2)

def reading (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) : UnitReading := fun u c b v =>
  readBlock rule u (untyped c b v)

instance flatSingletons : MeasurableSingletonClass Flat := inferInstance
instance flatCountable : Countable Flat := inferInstance
instance dataSingletons : MeasurableSingletonClass Data := Prod.instMeasurableSingletonClass
instance dataCountable : Countable Data := instCountableProd
instance entriesSingletons : MeasurableSingletonClass (List Entry) := inferInstance

theorem countable_measurable {β : Type} [MeasurableSpace β] (f : Data × List Entry → β) : Measurable f := by
  have : MeasurableSingletonClass (Data × List Entry) := Prod.instMeasurableSingletonClass
  have : Countable (Data × List Entry) := instCountableProd
  exact measurable_of_countable f

theorem flat_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable (flat : BlockAtom c b → Flat) :=
  measurable_of_countable _

theorem readBlock_measurable {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} (h : ∀ n k, Measurable (rule n k)) (u) :
    Measurable (readBlock rule u) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun v : Data × BlockSeeds => (v.1,rule (codeN i.unpair.1) (codeH i.unpair.1) v) :=
    measurable_fst.prodMk (h _ _)
  let F : Data × List Entry → ℝ≥0∞ := fun w => entryOf u i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2 w.1 w.2
  have h2 : Measurable F := countable_measurable F
  have h3 : (fun v => readBlock rule u v i) = F ∘ fun v => (v.1,rule (codeN i.unpair.1) (codeH i.unpair.1) v) := rfl
  rw [h3]
  exact h2.comp h1

theorem untyped_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable (untyped c b) :=
  (measurable_const.prodMk ((flat_measurable c b).comp measurable_fst)).prodMk measurable_snd

theorem reading_borel {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} (h : ∀ n k, Measurable (rule n k)) (u c b) :
    Measurable (reading rule u c b) := (readBlock_measurable h u).comp (untyped_measurable c b)

section Types

/-- `flat` with free lengths. -/
def flatOf {s k d t : ℕ} (A : P596.GAtom s k d t) : Flat :=
  (List.ofFn fun i => List.ofFn (A.1.1.1.2 i),List.ofFn fun i => (A.1.1.2.1 i,A.1.1.2.2 i),List.ofFn A.1.2,List.ofFn A.2)

theorem flat_hEq {s k d t s' k' d' t' : ℕ} (hs : s = s') (hk : k = k') (hd : d = d') (ht : t = t') (G : Flat × BlockSeeds → ℕ → ℝ≥0∞) :
    HEq (fun v : P596.GAtom s k d t × BlockSeeds => G (flatOf v.1,v.2)) (fun v : P596.GAtom s' k' d' t' × BlockSeeds => G (flatOf v.1,v.2)) := by
  subst hs hk hd ht; rfl

end Types

theorem reading_local (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) : LocalUnitReading (reading rule) := by
  intro u c b c' b' h
  have hd : c.dim b = c'.dim b' := by
    have := congrArg List.length h.2.2.1
    simp only [List.length_map] at this
    exact this
  have h1 := flat_hEq h.2.2.2.1 h.2.2.2.2.1 hd h.2.2.2.2.2.1 fun v => readBlock rule u ((localNumber ⟨c',b'⟩,v.1),v.2)
  have h2 : reading rule u c b = fun v => readBlock rule u ((localNumber ⟨c',b'⟩,flat v.1),v.2) := by
    funext v; rw [reading, untyped, number_of_same h]
  rw [h2]
  exact h1

/-! What the slots say, if the actual scene is a candidate. -/

section Bounds
variable {n q k : ℕ} {d : Data} {Λ : List Entry} {S : Scene}

theorem entry_mark (u) (n h q k l : ℕ) (d : Data) (Λ : List Entry) :
    entryOf u (code n h q k) l 2 d Λ = if Settled n q k d Λ then 1 else 0 := by simp [entryOf]

theorem entry_cost (u : (ℕ → ℝ) × (ℕ → ℝ)) (n h q k l : ℕ) (e : Bool) (d : Data) (Λ : List Entry) :
    entryOf u (code n h q k) l (if e then 1 else 0) d Λ =
      (⨅ S ∈ Candidates n q k d Λ, S.cost e q (4*k+3)) / ENNReal.ofReal (if e then u.2 l else u.1 l) := by
  cases e <;> simp [entryOf]

theorem entry_le (hS : S ∈ Candidates n q k d Λ) (u h l) (e : Bool) : entryOf u (code n h q k) l (if e then 1 else 0) d Λ ≤
    S.cost e q (4*k+3) / ENNReal.ofReal (if e then u.2 l else u.1 l) := by
  rw [entry_cost]
  exact ENNReal.div_le_div_right (iInf₂_le S hS) _

theorem le_entry (hS : S ∈ Candidates n q k d Λ) (hB : Settled n q k d Λ) (u h l) (e : Bool) :
    S.cost e q (2*k+1) / ENNReal.ofReal (if e then u.2 l else u.1 l) ≤ entryOf u (code n h q k) l (if e then 1 else 0) d Λ := by
  rw [entry_cost]
  exact ENNReal.div_le_div_right (le_iInf₂ fun S' hS' => hB S hS S' hS' e) _

end Bounds
end CriticalFK.P1856
