import CriticalFK.P192Push

/-! P192: one subsequence for countably many pieces, and the sum of their couplings. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192

variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]
  [StandardBorelSpace F] {good : (ℕ → E) → F → Prop}

def PieceCoupling {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (μ : ℕ → Measure E)
    (ν : Measure F) (good : (ℕ → E) → F → Prop) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ R, Along μ ν good (r ∘ s) R

/-- The diagonal subsequence. -/
theorem common_subsequence {μ : ℕ → ℕ → Measure E} {ν : ℕ → Measure F}
    [∀ m, IsFiniteMeasure (ν m)] (hg : TailGood good)
    (hp : ∀ m, PieceCoupling (μ m) (ν m) good) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ m, ∃ R, Along (μ m) (ν m) good (r ∘ s) R := by
  choose S hS R hR using fun (m : ℕ) (q : {q : ℕ → ℕ // StrictMono q}) => hp m (r ∘ q.1) (hr.comp q.2)
  let U : ℕ → {q : ℕ → ℕ // StrictMono q} := fun m =>
    Nat.rec ⟨id, strictMono_id⟩ (fun m q => ⟨q.1 ∘ S m q, q.2.comp (hS m q)⟩) m
  have hU (m : ℕ) : (U (m + 1)).1 = (U m).1 ∘ S m (U m) := rfl
  let s : ℕ → ℕ := fun j => (U j).1 j
  have hs : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change (U j).1 j < (U (j + 1)).1 (j + 1)
    rw [hU]
    exact (U j).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ((hS j (U j)).id_le _))
  have hsub (m k : ℕ) : ∃ t : ℕ → ℕ, StrictMono t ∧ (U (m + k)).1 = (U m).1 ∘ t := by
    induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      obtain ⟨t, ht, he⟩ := ih
      refine ⟨t ∘ S (m + k) (U (m + k)), ht.comp (hS _ _), ?_⟩
      change (U (m + k + 1)).1 = _
      rw [hU, he]
      rfl
  refine ⟨s, hs, fun m => ?_⟩
  choose T hT hTe using hsub (m + 1)
  let t : ℕ → ℕ := fun j => T (j - (m + 1)) j
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j => (hT (j - (m + 1))).id_le j) tendsto_id
  refine (hR m (U m)).reindex hg ht ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with j hj
  have e := hTe (j - (m + 1))
  rw [Nat.add_sub_cancel' hj] at e
  change r ((U j).1 j) = r ((U m).1 (S m (U m) (t j)))
  rw [e]
  rfl

omit [StandardBorelSpace E] [StandardBorelSpace F] in
/-- Adding the couplings of the pieces. -/
theorem along_sum {μ : ℕ → ℕ → Measure E} {ν : ℕ → Measure F} {μ' : ℕ → Measure E}
    {d : ℕ → ℕ} (hle : ∀ n, Measure.sum (fun m => μ m n) ≤ μ' n)
    {R : ℕ → Measure (Rec E F)} (h : ∀ m, Along (μ m) (ν m) good d (R m)) :
    Along μ' (Measure.sum ν) good d (Measure.sum R) := by
  refine ⟨?_, ?_, fun j => ?_, ?_, ?_⟩
  · rw [Measure.map_sum measurable_snd.fst.aemeasurable]
    congr 1
    funext m
    exact (h m).right
  · exact Measure.ae_sum_iff.2 fun m => (h m).le_one
  · refine le_trans ?_ (hle (d j))
    have hx : Measurable (fun w : Rec E F => w.1 j) := (measurable_pi_apply j).comp measurable_fst
    rw [withDensity_sum, Measure.map_sum hx.aemeasurable]
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    exact ENNReal.tsum_le_tsum fun m => (h m).left j A
  · exact Measure.ae_sum_iff.2 fun m => (h m).keep
  · exact Measure.ae_sum_iff.2 fun m => (h m).good

omit [StandardBorelSpace E] [StandardBorelSpace F] in
/-- Eventually almost all mass keeps its place. -/
theorem along_loss {μ : ℕ → Measure E} {ν : Measure F} [IsFiniteMeasure ν] {d : ℕ → ℕ}
    {R : Measure (Rec E F)} (h : Along μ ν good d R) :
    Tendsto (fun j => ∫⁻ w, (1 - w.2.2 j) ∂R) atTop (𝓝 0) := by
  have := h.finite
  have hm (j : ℕ) : Measurable (fun w : Rec E F => 1 - w.2.2 j) :=
    measurable_const.sub ((measurable_pi_apply j).comp measurable_snd.snd)
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := R) (f := fun _ => 0) (fun _ => 1) hm
    (fun j => ae_of_all _ fun w => tsub_le_self) (by simp)
    (h.keep.mono fun w hw => by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds hw (Or.inl ENNReal.one_ne_top))
  simpa using h1

end CriticalFK.P192
