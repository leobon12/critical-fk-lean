import CriticalFK.P492FiniteBounds
import CriticalFK.S48DefsNear

/-! Finite observations of a tape. At fixed disk and depth, nearness depends
on a countable, measurably read code. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P492
open S48

instance sideLengths_countable : Countable S08.SideLengths :=
  Function.Injective.countable (f := fun b : S08.SideLengths => (b.left, b.right))
    (by intro a b h; cases a; cases b; simpa using h)

def TapeCode (B : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => (Fin (B + 1) → S08.SideLengths) × (Fin (B + 1) → Bool) ×
    (Fin (B + 1) → TapeCode B d)

instance tapeCode_countable (B d : ℕ) : Countable (TapeCode B d) := by
  induction d with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ d ih =>
    change Countable ((Fin (B + 1) → S08.SideLengths) × (Fin (B + 1) → Bool) ×
      (Fin (B + 1) → TapeCode B d))
    infer_instance

instance tapeCode_space (B : ℕ) : (d : ℕ) → MeasurableSpace (TapeCode B d)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | d + 1 => letI := tapeCode_space B d
             inferInstanceAs (MeasurableSpace ((Fin (B + 1) → S08.SideLengths) ×
               (Fin (B + 1) → Bool) × (Fin (B + 1) → TapeCode B d)))
instance tapeCode_singleton (B d : ℕ) : MeasurableSingletonClass (TapeCode B d) := by
  induction d with
  | zero => exact inferInstanceAs (MeasurableSingletonClass Unit)
  | succ d ih =>
    exact inferInstanceAs (MeasurableSingletonClass ((Fin (B + 1) → S08.SideLengths) ×
      (Fin (B + 1) → Bool) × (Fin (B + 1) → TapeCode B d)))

def readCode (B : ℕ) : (d : ℕ) → Tape → TapeCode B d
  | 0, _ => ()
  | d + 1, τ => (fun k => splitOf k (τ [] 0),
    fun i => decide ((τ [] i : ℝ) < 1 / 2), fun i => readCode B d (childTape τ i))

theorem measurable_splitOf (k : ℕ) : Measurable (splitOf k) := by
  let f : unitInterval → ℕ := fun u => min ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ (k - 2)
  have hf : Measurable f := (measurable_subtype_coe.mul_const _).nat_floor.min measurable_const
  exact (measurable_of_countable (fun m : ℕ => (⟨m, k - 2 - m⟩ : S08.SideLengths))).comp hf

theorem measurable_childTape (i : ℕ) : Measurable (fun τ => childTape τ i) := by
  exact Measurable.of_eval fun v => measurable_pi_apply (i :: v)

theorem measurable_readCode (B d : ℕ) : Measurable (readCode B d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    have h1 : Measurable (fun τ : Tape => fun k : Fin (B + 1) => splitOf k (τ [] 0)) :=
      Measurable.of_eval fun k => (measurable_splitOf k).comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply []))
    have h2 : Measurable (fun τ : Tape => fun i : Fin (B + 1) => decide ((τ [] i : ℝ) < 1 / 2)) := by
      refine Measurable.of_eval fun i => ?_
      change Measurable (fun τ : Tape => if (τ [] i : ℝ) < 1 / 2 then true else false)
      exact Measurable.ite (measurableSet_lt
        (measurable_subtype_coe.comp ((measurable_pi_apply i.val).comp (measurable_pi_apply []))) measurable_const)
        measurable_const measurable_const
    have h3 : Measurable (fun τ : Tape => fun i : Fin (B + 1) => readCode B d (childTape τ i)) :=
      Measurable.of_eval fun i => ih.comp (measurable_childTape i)
    exact h1.prodMk (h2.prodMk h3)

theorem run_length {D : S08.Filling} {E : Piece D} {b w l}
    (h : Run D E b w l) : l.length = w.length + 1 := by
  induction h with
  | stop => rfl
  | step U b c a w l C E hU hc hC ha hr ih => simpa using congrArg Nat.succ ih

theorem explores_code {B d : ℕ} {D : S08.Filling} (hD : dartCount D ≤ B)
    {τ σ : Tape} (hc : readCode B (d + 1) τ = readCode B (d + 1) σ)
    {b w l} (h : Explores (D, τ) b w l) : Explores (D, σ) b w l := by
  have hsplit := congrArg (fun c : TapeCode B (d + 1) => c.1
    ⟨D.1, Nat.lt_succ_of_le ((perimeter_le_dartCount D).trans hD)⟩) hc
  have hbits (i : ℕ) (hi : i ≤ B) : ((τ [] i : ℝ) < 1 / 2) ↔ ((σ [] i : ℝ) < 1 / 2) := by
    have hh := congrArg (fun c : TapeCode B (d + 1) => c.2.1 ⟨i, Nat.lt_succ_of_le hi⟩) hc
    simpa only [readCode, decide_eq_decide] using hh
  have hfair {w : List F14.Step} {l : List (Piece D)}
      (hr : Run D (wholePiece D) b w l) : FairWord τ w ↔ FairWord σ w := by
    have hlen : w.length ≤ B := (run_bounds hr).1.trans hD
    have hi {i : ℕ} {s : F14.Side} {r : List ℕ} (hw : w[i]? = some (.face s r)) : i + 1 ≤ B := by
      have hi := (List.getElem?_eq_some_iff.1 hw).1
      omega
    exact ⟨fun hf i s r hw => (hf i s r hw).trans (hbits (i + 1) (hi hw)),
      fun hf i s r hw => (hf i s r hw).trans (hbits (i + 1) (hi hw)).symm⟩
  exact ⟨h.1, h.2.1.trans hsplit, h.2.2.1, (hfair h.2.2.1).1 h.2.2.2.1,
    fun w' l' hr hf => h.2.2.2.2 w' l' hr ((hfair hr).2 hf)⟩

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem treeNear_code {B d : ℕ} {D : S08.Filling} (hD : dartCount D ≤ B)
    {τ σ : Tape} (hc : readCode B d τ = readCode B d σ)
    {ε : ℝ} {cell : S03.DiskDart D.2 → Set ST3.Sphere} {ω : Ω} {view : ℂ → ℂ}
    (h : TreeNear T ε d (D, τ) cell ω view) : TreeNear T ε d (D, σ) cell ω view := by
  induction d generalizing D τ σ ω view with
  | zero => exact h
  | succ d ih =>
    obtain ⟨h0, b, w, l, he, hp, m, hm, hj, hs, hk⟩ := h
    refine ⟨h0, b, w, l, explores_code hD hc he, hp, m, hm, hj, hs, fun j => ?_⟩
    obtain ⟨P, hP, hn⟩ := hk j
    have hlen := (List.getElem?_eq_some_iff.1 hP).1
    rw [run_length he.2.2.1] at hlen
    have hi : m j ≤ B := (Nat.le_of_lt_succ hlen).trans ((run_bounds he.2.2.1).1.trans hD)
    have hchild : readCode B d (childTape τ (m j)) = readCode B d (childTape σ (m j)) :=
      congrArg (fun c : TapeCode B (d + 1) => c.2.2 ⟨m j, Nat.lt_succ_of_le hi⟩) hc
    have hPbound : dartCount P.filling ≤ B :=
      ((run_bounds he.2.2.1).2 P (List.mem_iff_getElem?.2 ⟨m j, hP⟩)).trans hD
    exact ⟨P, hP, hn.1, ih hPbound hchild hn.2⟩

theorem near_code {d : ℕ} {D : S08.Filling} {τ σ : Tape}
    (hc : readCode (dartCount D) d τ = readCode (dartCount D) d σ)
    {ε : ℝ} {ω : Ω} : Near T d ε (D, τ) ω ↔ Near T d ε (D, σ) ω := by
  constructor <;> rintro ⟨F, hs, ht⟩
  · exact ⟨F, hs, treeNear_code le_rfl hc ht⟩
  · exact ⟨F, hs, treeNear_code le_rfl hc.symm ht⟩

#print axioms near_code
end CriticalFK.P492
