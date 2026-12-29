import CriticalFK.P546Reads
import CriticalFK.P548Chain
import CriticalFK.P896Gap1
import CriticalFK.P589Passage
import CriticalFK.P368Codes
import CriticalFK.I01DefsActualSupport
import CriticalFK.I01DefsSurface

/-! P548: the comparison of graph distance and metric in a chart, written with the countably many passage profiles. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- One finite map with its tape for each stage. -/
abbrev Stages := ℕ → Σ k : ℕ, FiniteSample k

/-- The walks of the stages in the chart q; the passage data of all extractions are of this form at each sample. -/
def det (s : Stages) (T : ℕ → ℝ) (q : WalkChart) : S17.PassageData Unit q.1 (fun _ => WalkCode) where
  available _ j w := walkAvailable (s j).2 w q
  draw _ j w := walkDraw (s j).2 w q
  edges _ _ w := w.steps.length
  vertex _ j w := walkVertex (s j).2 w q
  part _ := WalkCode.part
  reverse _ := WalkCode.reverse
  denominator := T

/-- Lower and upper passage profile of all tests. -/
abbrev Prof := ℕ → ℝ≥0∞ × ℝ≥0∞

def stageArray (s : Stages) (T : ℕ → ℝ) := placedPassage s (fun _ => ContinuousMap.id ST1.Sphere) T

def prof (s : Stages) (T : ℕ → ℝ) : Prof := fun n =>
  ((stageArray s T).lowerProfile n,(stageArray s T).upperProfile n)

/-- From some slack on, all paths of the test stay in a compact part of the window. -/
def Inside (O : Window) (n : ℕ) : Prop := ∃ k, closure (tests n k).confinement ⊆ pt '' (O : Set ℂ)

/-- The test asks for no winding passage. Only such tests are compared with a metric; a curve near a closed one need not
be closed. -/
def Plain (n : ℕ) : Prop := ∀ t ∈ (testCode n).2.2, t.1 < (testCode n).1.length

/-- A curve in the chart as a path in the sphere. -/
def onSphere {O : Window} (γ : C(unitInterval, O)) (t : ℝ) : ST1.Sphere := pt (γ (projIcc 0 1 zero_le_one t))

/-- The upper comparison, read from the profiles of the tests inside the window. -/
def UpperRead (O : Window) (d : P02.Distance O) (C : ℝ≥0) (v : Prof) : Prop :=
  ∀ n, Inside O n → Plain n → ∀ γ : C(unitInterval, O), (∃ s t, γ s ≠ γ t) → P02.curveLength d γ < ∞ →
    (∀ k, (tests n k).Accepts (onSphere γ)) → (v n).2 ≤ C * P02.curveLength d γ

/-- Distance between the first two ports of the test. -/
def portDistance (O : Window) (d : P02.Distance O) (n k : ℕ) (h : 1 < (testCode n).1.length) : ℝ≥0∞ :=
  ⨅ (x : O) (_ : pt x ∈ (tests n k).port ⟨0,zero_lt_one.trans h⟩) (y : O) (_ : pt y ∈ (tests n k).port ⟨1,h⟩), d (x,y)

/-- The lower comparison, read from the profiles of the tests inside the window. -/
def LowerRead (O : Window) (d : P02.Distance O) (c : ℝ≥0) (v : Prof) : Prop :=
  ∀ n, Inside O n → ∀ (h : 1 < (testCode n).1.length) (k : ℕ), (c : ℝ≥0∞) * portDistance O d n k h ≤ (v n).1

theorem onSphere_continuous {O : Window} (γ : C(unitInterval, O)) : Continuous (onSphere γ) :=
  (OnePoint.continuous_coe.comp continuous_subtype_val).comp (γ.continuous.comp continuous_projIcc)

theorem onSphere_of_mem {O : Window} (γ : C(unitInterval, O)) (t : unitInterval) : onSphere γ t = pt (γ t) := by
  unfold onSphere; rw [projIcc_val]

theorem Inside.support {O : Window} {n : ℕ} (h : Inside O n) : testSupport n ⊆ (O : Set ℂ) := by
  obtain ⟨k, hk⟩ := h
  intro z hz
  have h1 : z ∈ closure (pt ⁻¹' (tests n k).confinement) := mem_iInter.1 hz k
  have h2 : pt z ∈ closure (tests n k).confinement :=
    (OnePoint.continuous_coe.closure_preimage_subset _) h1
  obtain ⟨z', hz', he⟩ := hk h2
  rwa [← OnePoint.coe_injective he]

theorem mem_array {s : Stages} {T : ℕ → ℝ} {j n k : ℕ} {w : WalkCode} :
    w ∈ (stageArray s T).test j n k ↔ w.Valid (s j).2 ∧ (tests n k).Reads (walkPoint (s j).2 w) := Iff.rfl

theorem walk_eq {q : WalkChart} {k : ℕ} {x : FiniteSample k} {w : WalkCode} (h : walkAvailable x w q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : walkPoint x w t = pt (walkDraw x w q ⟨t, ht⟩) := (P896.draw_spec h ⟨t, ht⟩).symm

/-- From the comparison to the profiles, upper half. -/
theorem upper_read {s : Stages} {T : ℕ → ℝ} {q : WalkChart} {d : P02.Distance q.1} {C : ℝ≥0}
    (h : S17.UpperAt (det s T q) d C ()) {n : ℕ} (hpl : Plain n) {γ : C(unitInterval, q.1)} (hn : ∃ s t, γ s ≠ γ t)
    (hf : P02.curveLength d γ < ∞) (hγ : ∀ k, (tests n k).Accepts (onSphere γ)) :
    (prof s T n).2 ≤ C * P02.curveLength d γ := by
  refine iSup_le fun k => ?_
  obtain ⟨o1, o2, o3⟩ := P502.tests_open n k
  have hc := onSphere_continuous γ
  obtain ⟨ρ, hρ, hρ0⟩ := ((accepts_of_chain o1 o2 o3 hc (hγ k)).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN, hfine⟩ := exists_fine hc hρ0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let p : S17.PortInstruction q.1 := ⟨N, fun _ => univ, fun i => {x | dist (pt x) (onSphere γ (((i : ℕ) : ℝ) / N)) < ρ}⟩
  have hpo : p.IsOpen := ⟨fun _ => isOpen_univ, fun i =>
    isOpen_lt ((OnePoint.continuous_coe.comp continuous_subtype_val).dist continuous_const) continuous_const⟩
  have hp : S17.Follows p γ := by
    have hm : ∀ i : Fin (N + 1), ((i : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast Nat.lt_succ_iff.1 i.2)⟩
    refine ⟨fun i => ⟨((i : ℕ) : ℝ) / N, hm i⟩, fun i j hij => ?_, ?_, ?_, fun _ => mem_univ _, fun i t ht => ?_⟩
    · exact Subtype.coe_le_coe.1 (by
        change ((i : ℕ) : ℝ) / N ≤ ((j : ℕ) : ℝ) / N
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
        gcongr)
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by change (N : ℝ) / N = 1; exact div_self hN'.ne')
    · have h1 : ((i : ℕ) : ℝ) / N ≤ t := ht.1
      have h2 : (t : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) / N := ht.2
      change dist (pt (γ t)) _ < ρ
      rw [← onSphere_of_mem]
      refine hfine t t.2 _ (hm i.castSucc) ?_
      change |(t : ℝ) - ((i : ℕ) : ℝ) / N| ≤ _
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      push_cast at h2
      rw [add_div] at h2
      linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  refine limsup_le_of_le (by isBoundedDefault) ((h γ hn hf p (P368.strictly_of_follows hpo hp) ε hε).mono ?_)
  rintro j ⟨w, hw, ⟨t, ht, h0, h1, -, htube⟩, hcost⟩
  refine (iInf_le _ (⟨w, ?_⟩ : (stageArray s T).test j n k)).trans hcost
  refine mem_array.2 ⟨hw.1, (P546.reads_code hpl k _).2 ?_⟩
  refine hρ N hN hfine (walkPoint (s j).2 w) (fun i => t ⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩) (P589.walkPoint_continuous _ _ hw.1)
    ⟨fun a b hab => ?_, ?_, ?_, fun i hi u hu => ?_⟩
  · exact Subtype.coe_le_coe.2 (ht (by change min a N ≤ min b N; omega))
  · have : (⟨min 0 N, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp)
    simp only [this]
    exact congrArg Subtype.val h0
  · have : (⟨min N N, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
    simp only [this]
    exact congrArg Subtype.val h1
  · have e1 : (⟨min i N, by omega⟩ : Fin (N + 1)) = (⟨i, hi⟩ : Fin N).castSucc := Fin.ext (by
      change min i N = i; omega)
    have e2 : (⟨min (i + 1) N, by omega⟩ : Fin (N + 1)) = (⟨i, hi⟩ : Fin N).succ := Fin.ext (by
      change min (i + 1) N = i + 1; omega)
    simp only [e1, e2] at hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(t _).2.1.trans hu.1, hu.2.trans (t _).2.2⟩
    rw [walk_eq hw hu']
    exact htube ⟨i, hi⟩ ⟨u, hu'⟩ ⟨hu.1, hu.2⟩

end CriticalFK.P548
