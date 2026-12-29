import CriticalFK.P1651Key
import CriticalFK.P1115

/-! P1867: which primary address names the child which a face request selects: a Borel reading of a finite map and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1867
open I01 P564 P1641

/-- Jumps of a trace above the cutoff (the list of `mosaicJumpIndices`). -/
def bigSteps {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (P : ℝ) (κ : ℚ) : List ℕ :=
  (List.range tr.length).filter fun i =>
    match ((tr[i]?).map (·.step) : Option F14.Step) with
    | some (.bridge _ j) => !true ∧ (κ:ℝ)*P < j
    | some (.face _ runs) => true ∧ (κ:ℝ)*P < max runs.length runs.sum
    | none => false

/-- The callers which the caller named n detaches, in the order of time. -/
def kids (x : PalmSample) (n : S12.Address) : List (FanCaller (ST1.representative x.2.1.1.1)) :=
  ((mosaicCaller x n).map fun c => (callerTrace x.2.1 c).map (detachedCaller x.2.1 c)).getD []

/-- The caller at the primary address b is cut off at the face jump number r (cutoff κ) of the caller named n. -/
def Picked (x : PalmSample) (P : ℝ) (κ : ℚ) (n b : S12.Address) (r : ℕ) : Prop :=
  ∃ l d, (mosaicJumpIndices x n P κ true)[r]? = some l ∧ (kids x n)[l]? = some d ∧ finiteCaller x b = some d

/-- Trace of n, detached callers of n, caller at b. -/
abbrev Kin {n : ℕ+} (M : ST1.Decorated n) := List (PeelEvent M) × List (FanCaller M) × Option (FanCaller M)

def kinOf (n b : S12.Address) (z : PalmSample) : Kin (ST1.representative z.2.1.1.1) := (mosaicTrace z n,kids z n,finiteCaller z b)

section
variable {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))

theorem kin_marks (n b : S12.Address) (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) :
    kinOf n b (tapeAt M t (m,u)) = kinOf n b (tapeAt M t (ST1.cornerMarks _,u)) := by
  have h1 : finiteCaller (tapeAt M t (m,u)) b = finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) b :=
    P505.finiteCaller_marks m (ST1.cornerMarks _) u t b
  have h0 : mosaicCaller (tapeAt M t (m,u)) n = mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) n := mosaicCaller_marks (t := t) (m,u) (ST1.cornerMarks _,u) rfl n
  have h2 : callerTrace (tapeAt M t (m,u)).2.1 = callerTrace (tapeAt M t (ST1.cornerMarks _,u)).2.1 :=
    funext fun c => P505.callerTrace_marks m (ST1.cornerMarks _) u c
  have h3 : detachedCaller (tapeAt M t (m,u)).2.1 = detachedCaller (tapeAt M t (ST1.cornerMarks _,u)).2.1 := rfl
  unfold kinOf mosaicTrace kids
  rw [h0, h1, h2, h3]

theorem kin_measurable (n b : S12.Address) :
    Measurable (β := Kin (ST1.representative M)) fun u : Seeds => kinOf n b (tapeAt M t (ST1.cornerMarks _,u)) := by
  have h1 : Measurable (β := Option (Cl (corner M))) fun u : Seeds => finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) b :=
    (P505.finiteCaller_measurable (corner M) t b).mono le_rfl le_top
  have h0 : Measurable (β := Option (Cl (corner M))) fun u : Seeds => mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) n :=
    mosaicCaller_measurable (corner M) t n
  have h3 : Measurable (β := List (Ev (corner M))) fun u : Seeds => mosaicTrace (tapeAt M t (ST1.cornerMarks _,u)) n :=
    measurable_varying (B := List (Ev (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
      (o.map (callerTrace (k := k) (corner M,u))).getD []) (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Ev (corner M))))
        | some c => exact callerTrace_measurable (corner M) c) h0
  have h4 (c : Cl (corner M)) (l : List (Ev (corner M))) : Measurable (β := List (Cl (corner M)))
      fun u : Seeds => l.map (detachedCaller (k := k) (corner M,u) c) := by
    induction l with
    | nil => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Cl (corner M))))
    | cons e l ih =>
      exact (measurable_of_countable fun p : Cl (corner M) × List (Cl (corner M)) => p.1 :: p.2).comp
        ((detachedCaller_measurable (corner M) c e).prodMk ih)
  have h5 : Measurable (β := List (Cl (corner M))) fun u : Seeds => kids (tapeAt M t (ST1.cornerMarks _,u)) n :=
    measurable_varying (B := List (Cl (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
      (o.map fun c => (callerTrace (k := k) (corner M,u) c).map (detachedCaller (k := k) (corner M,u) c)).getD [])
      (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Cl (corner M))))
        | some c => exact measurable_varying (B := List (Cl (corner M))) (h4 c) (callerTrace_measurable (corner M) c)) h0
  exact h3.prodMk (h5.prodMk h1)
end

/-- Every reader of `kinOf` is Borel. -/
theorem kin_reader {B : Type} [MeasurableSpace B] (n b : S12.Address) (W : (Σ c : Cls, Kin c.map) → B) :
    Measurable fun z : PalmSample => W ⟨cls z,kinOf n b z⟩ := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds => W ⟨⟨k,q.1⟩,kinOf n b (tapeAt q.1 t (ST1.cornerMarks _,q.2))⟩ :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable fun d : Kin (ST1.representative M) => W ⟨⟨k,M⟩,d⟩).comp (kin_measurable M t n b)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg (fun d : Kin (ST1.representative x.1.1) => W ⟨⟨k,x.1.1⟩,d⟩) (kin_marks x.1.1 t n b x.1.2 x.2)

theorem picked_measurable (P : ℝ) (κ : ℚ) (n b : S12.Address) (r : ℕ) : Measurable fun x : PalmSample => Picked x P κ n b r :=
  kin_reader n b fun q : (Σ c : Cls, Kin c.map) => ∃ l d, (bigSteps q.2.1 P κ)[r]? = some l ∧ q.2.2.1[l]? = some d ∧ q.2.2.2 = some d

/-! The least number with a property, 0-1 valued readings. -/

theorem total (S : ℕ → Prop) : ∃ N, S N ∨ ∀ M, ¬ S M := by
  by_cases h : ∃ N, S N
  · exact h.imp fun _ => .inl
  · exact ⟨0, .inr fun M hM => h ⟨M, hM⟩⟩

def least (S : ℕ → Prop) : ℕ := Nat.find (total S)

theorem least_measurable {A : Type*} [MeasurableSpace A] {S : A → ℕ → Prop} (h : ∀ N, MeasurableSet {a | S a N}) : Measurable fun a => least (S a) := by
  refine measurable_find (p := fun a N => S a N ∨ ∀ M, ¬ S a M) (fun a => total (S a)) fun N => ?_
  have e : {a | S a N ∨ ∀ M, ¬ S a M} = {a | S a N} ∪ ⋂ M, {a | S a M}ᶜ := by ext a; simp
  rw [e]; exact (h N).union (.iInter fun M => (h M).compl)

theorem least_eq {S : ℕ → Prop} {N : ℕ} (h : S N) (h' : ∀ M, S M → M = N) : least S = N := by
  rcases Nat.find_spec (total S) with h1 | h1
  · exact h' _ h1
  · exact absurd h (h1 N)

/-- The code of the address of the selected child. -/
def childCode (κ : ℚ) (n : S12.Address) (i : ℕ) (P : ℝ) (z : PalmSample × MosaicMarks) : ℕ :=
  least fun N => ∃ b : S12.Address, Encodable.encode b = N ∧ Picked z.1 P κ n b (z.2.2[i]?.getD 0)

theorem childCode_measurable (κ : ℚ) (n : S12.Address) (i : ℕ) (P : ℝ) : Measurable (childCode κ n i P) := by
  refine least_measurable fun N => ?_
  have e : {z : PalmSample × MosaicMarks | ∃ b : S12.Address, Encodable.encode b = N ∧ Picked z.1 P κ n b (z.2.2[i]?.getD 0)} =
      ⋃ b : S12.Address, ⋃ _ : Encodable.encode b = N, {z | Picked z.1 P κ n b (z.2.2[i]?.getD 0)} := by ext z; simp
  rw [e]
  refine .iUnion fun b => .iUnion fun _ => measurableSet_setOfPred.2 ?_
  exact P564.measurable_varying (f := fun (z : PalmSample × MosaicMarks) (r : ℕ) => Picked z.1 P κ n b r)
    (fun r => (picked_measurable P κ n b r).comp measurable_fst)
    ((measurable_of_countable fun l : List ℕ => l[i]?.getD 0).comp measurable_snd.snd)

theorem childCode_eq {κ : ℚ} {n b : S12.Address} {i : ℕ} {P : ℝ} {z : PalmSample × MosaicMarks} (h : Picked z.1 P κ n b (z.2.2[i]?.getD 0))
    (h' : ∀ b', Picked z.1 P κ n b' (z.2.2[i]?.getD 0) → b' = b) : childCode κ n i P z = Encodable.encode b :=
  least_eq ⟨b, rfl, h⟩ fun M ⟨b', e, hb⟩ => by rw [← e, h' b' hb]

end CriticalFK.P1867
#print axioms CriticalFK.P1867.childCode_measurable
