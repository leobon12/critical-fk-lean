import CriticalFK.P2243Closed

/-! P2243, Way B: the reader of `P1856` for scenes with a known head. If the private tape shows the head (`HeadSeen`), only scenes with this head
are candidates, and `P2052.ExactR` does the work of `P1856.Case.Exact`. This file: candidates, slots, mark (after `P1856Reading`, `P1856Settle`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2243
open I01 P705 P1856

/-- The function `read` finds the head from raw block and tape, for large sizes. -/
def Reads (read : Data × BlockSeeds → ℕ) (C : Case) : Prop := ∀ (bound : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
  ∀ᶠ j in atTop, C.stage bound j {s | read (C.raw j s) ≠ P2052.head (C.scene j s)} ≤ ε

/-- Raw block and tape show the head. -/
def HeadSeen : Prop := ∃ read : Data × BlockSeeds → ℕ, Measurable read ∧ ∀ C : Case, Reads read C

/-- The scenes which data, head and places do not exclude, and which leave no step out. -/
def Candidates (n q k : ℕ) (d : Data) (a : ℕ) (Λ : List Entry) : Set Scene :=
  {S | S.Certified (1 / ((n : ℝ) + 1)) (Zone q k) Λ d ∧ P2052.head S = a ∧ P2247.Closed S (Zone q k)}

/-- All candidates have nearly the same costs. -/
def Settled (n q k : ℕ) (d : Data) (a : ℕ) (Λ : List Entry) : Prop :=
  ∀ S ∈ Candidates n q k d a Λ, ∀ S' ∈ Candidates n q k d a Λ, ∀ e, S.cost e q (2*k+1) ≤ S'.cost e q (4*k+3)

/-- The number in the slot (m, l, r). -/
def entryOf (u : (ℕ → ℝ) × (ℕ → ℝ)) (m l r : ℕ) (d : Data) (a : ℕ) (Λ : List Entry) : ℝ≥0∞ :=
  if r = 2 then (if Settled (codeN m) (codeQ m) (codeK m) d a Λ then 1 else 0)
  else (⨅ S ∈ Candidates (codeN m) (codeQ m) (codeK m) d a Λ, S.cost (r == 1) (codeQ m) (4 * codeK m + 3)) /
    ENNReal.ofReal (if r = 1 then u.2 l else u.1 l)

/-- The reading of a raw block with its tapes, without types. -/
def readBlock (read : Data × BlockSeeds → ℕ) (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) (u : (ℕ → ℝ) × (ℕ → ℝ)) (v : Data × BlockSeeds) (i : ℕ) : ℝ≥0∞ :=
  entryOf u i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2 v.1 (read v) (rule (codeN i.unpair.1) (codeH i.unpair.1) v)

def reading (read : Data × BlockSeeds → ℕ) (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) : UnitReading := fun u c b v =>
  readBlock read rule u (untyped c b v)

theorem read_measurable {A B β : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace β] {G : B → ℕ → β}
    (hG : ∀ a, Measurable fun w => G w a) {f : A → B} {r : A → ℕ} (hf : Measurable f) (hr : Measurable r) :
    Measurable fun v => G (f v) (r v) := by
  have h : Measurable fun w : B × ℕ => G w.1 w.2 := measurable_from_prod_countable_left hG
  exact h.comp (hf.prodMk hr)

theorem readBlock_measurable {read : Data × BlockSeeds → ℕ} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} (ha : Measurable read)
    (h : ∀ n k, Measurable (rule n k)) (u) : Measurable (readBlock read rule u) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun v : Data × BlockSeeds => (v.1,rule (codeN i.unpair.1) (codeH i.unpair.1) v) :=
    measurable_fst.prodMk (h _ _)
  let G : Data × List Entry → ℕ → ℝ≥0∞ := fun w a =>
    entryOf u i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2 w.1 a w.2
  have h2 (a : ℕ) : Measurable fun w => G w a := countable_measurable fun w => G w a
  have h3 : (fun v => readBlock read rule u v i) = fun v => G (v.1,rule (codeN i.unpair.1) (codeH i.unpair.1) v) (read v) := rfl
  rw [h3]
  exact read_measurable h2 h1 ha

theorem reading_borel {read : Data × BlockSeeds → ℕ} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} (ha : Measurable read)
    (h : ∀ n k, Measurable (rule n k)) (u c b) : Measurable (reading read rule u c b) :=
  (readBlock_measurable ha h u).comp (untyped_measurable c b)

theorem reading_local (read : Data × BlockSeeds → ℕ) (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) : LocalUnitReading (reading read rule) := by
  intro u c b c' b' h
  have hd : c.dim b = c'.dim b' := by
    have := congrArg List.length h.2.2.1
    simp only [List.length_map] at this
    exact this
  have h1 := flat_hEq h.2.2.2.1 h.2.2.2.2.1 hd h.2.2.2.2.2.1 fun v => readBlock read rule u ((localNumber ⟨c',b'⟩,v.1),v.2)
  have h2 : reading read rule u c b = fun v => readBlock read rule u ((localNumber ⟨c',b'⟩,flat v.1),v.2) := by
    funext v; rw [reading, untyped, number_of_same h]
  rw [h2]
  exact h1

/-! What the slots say, if the actual scene is a candidate. -/

section Bounds
variable {n q k : ℕ} {d : Data} {a : ℕ} {Λ : List Entry} {S : Scene}

theorem entry_mark (u) (n h q k l : ℕ) (d : Data) (a : ℕ) (Λ : List Entry) :
    entryOf u (code n h q k) l 2 d a Λ = if Settled n q k d a Λ then 1 else 0 := by simp [entryOf]

theorem entry_cost (u : (ℕ → ℝ) × (ℕ → ℝ)) (n h q k l : ℕ) (e : Bool) (d : Data) (a : ℕ) (Λ : List Entry) :
    entryOf u (code n h q k) l (if e then 1 else 0) d a Λ =
      (⨅ S ∈ Candidates n q k d a Λ, S.cost e q (4*k+3)) / ENNReal.ofReal (if e then u.2 l else u.1 l) := by
  cases e <;> simp [entryOf]

theorem entry_le (hS : S ∈ Candidates n q k d a Λ) (u h l) (e : Bool) : entryOf u (code n h q k) l (if e then 1 else 0) d a Λ ≤
    S.cost e q (4*k+3) / ENNReal.ofReal (if e then u.2 l else u.1 l) := by
  rw [entry_cost]
  exact ENNReal.div_le_div_right (iInf₂_le S hS) _

theorem le_entry (hS : S ∈ Candidates n q k d a Λ) (hB : Settled n q k d a Λ) (u h l) (e : Bool) :
    S.cost e q (2*k+1) / ENNReal.ofReal (if e then u.2 l else u.1 l) ≤ entryOf u (code n h q k) l (if e then 1 else 0) d a Λ := by
  rw [entry_cost]
  exact ENNReal.div_le_div_right (le_iInf₂ fun S' hS' => hB S hS S' hS' e) _

end Bounds
/-- How fine the scenes have to be for the test q with buffer number k. -/
theorem settled_of (hT : ∀ e, Transfers e) {q k : ℕ} (hk : 1 ≤ k) (hg : Good q k) : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ (n : ℕ) (d : Data) (a : ℕ)
    (Λ : List Entry) (S : Scene), 1 / ((n : ℝ) + 1) ≤ η₁ → S ∈ Candidates n q k d a Λ →
      (∀ S' ∈ Candidates n q k d a Λ, S.Alike S' (Zone q (2*k))) → Settled n q k d a Λ := by
  choose κ hκ hT using hT
  let κ₀ := max (κ false) (κ true)
  have hκ0 (e : Bool) : κ e ≤ κ₀ := by cases e; exacts [le_max_left _ _, le_max_right _ _]
  have hκ1 : 1 ≤ κ₀ := (hκ false).trans (hκ0 false)
  let γ := min (slack (2*k) - slack (2*k+1)) (min (slack (2*k+1) - slack (3*k+2)) (slack (3*k+2) - slack (4*k+3)))
  have hγ : 0 < γ := lt_min (sub_pos.2 (slack_strict (by omega))) (lt_min (sub_pos.2 (slack_strict (by omega)))
    (sub_pos.2 (slack_strict (by omega))))
  have g1 : γ ≤ slack (2*k) - slack (2*k+1) := min_le_left _ _
  have g2 : γ ≤ slack (2*k+1) - slack (3*k+2) := (min_le_right _ _).trans (min_le_left _ _)
  have g3 : γ ≤ slack (3*k+2) - slack (4*k+3) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := γ / κ₀
  have hδ : 0 < δ := div_pos hγ (by linarith)
  have hκδ (e : Bool) : κ e * δ ≤ γ := by
    calc κ e * δ ≤ κ₀ * δ := mul_le_mul_of_nonneg_right (hκ0 e) hδ.le
      _ = γ := mul_div_cancel₀ γ (by linarith)
  have hsub : Zone q (2*k) ⊆ Zone q k := preimage_mono (closure_mono (conf_anti q (by omega)))
  have hreg (e : Bool) (l : ℕ) (hl : 2*k+1 ≤ l) (p y : ST1.Sphere) (hy : y ∈ (tests q l).confinement)
      (hp : dist p y ≤ κ e * δ) : p ∈ pt '' Zone q (2*k) := by
    have h1 : p ∈ (tests q (2*k)).confinement :=
      conf_near q (r := κ e * δ) (l := 2*k+1) (by linarith [hκδ e]) (conf_anti q hl hy) hp
    obtain ⟨w, rfl⟩ := hg (closure_mono (conf_anti q (by omega)) (subset_closure h1))
    exact ⟨w, subset_closure h1, rfl⟩
  refine ⟨δ / 2, by positivity, fun n d a Λ S hn hS hA S₁ h1 S₂ h2 e => ?_⟩
  have hη : (0:ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have a1 : S.Agree S₁ δ (Zone q (2*k)) := agree_of hη (by linarith) hsub hS.1 h1.1 (hA S₁ h1)
  have a2 : S₂.Agree S δ (Zone q (2*k)) := (agree_of hη (by linarith) hsub hS.1 h2.1 (hA S₂ h2)).symm
  have e1 := hT e S S₁ δ (Zone q (2*k)) q (3*k+2) (2*k+1) hδ a1 (fun p y hy hp => hreg e _ le_rfl p y hy hp)
    (by change slack (3*k+2) + κ e * δ ≤ slack (2*k+1); linarith [hκδ e])
  have e2 := hT e S₂ S δ (Zone q (2*k)) q (4*k+3) (3*k+2) hδ a2 (fun p y hy hp => hreg e _ (by omega) p y hy hp)
    (by change slack (4*k+3) + κ e * δ ≤ slack (3*k+2); linarith [hκδ e])
  exact e1.trans e2

end CriticalFK.P2243
