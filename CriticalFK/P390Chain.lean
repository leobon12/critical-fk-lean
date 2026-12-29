import CriticalFK.S19StatementsSpine
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! P390: every stochastic matrix on the integers has a path measure with the
cylinder equations of S19 (Ionescu-Tulcea), so `spineLaw` is not junk. -/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- One row as a measure. -/
def row (T : ℕ → ℕ → ℝ≥0∞) (p : ℕ) : Measure ℕ :=
  Measure.sum fun q => T p q • Measure.dirac q

theorem row_singleton (T : ℕ → ℕ → ℝ≥0∞) (p q : ℕ) : row T p {q} = T p q := by
  rw [row, Measure.sum_apply _ (measurableSet_singleton q), tsum_eq_single q]
  · simp
  · intro r hr; simp [hr]

theorem row_prob {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) (p : ℕ) :
    IsProbabilityMeasure (row T p) :=
  ⟨by rw [row, Measure.sum_apply _ MeasurableSet.univ]; simpa using hT p⟩

def rowKernel (T : ℕ → ℕ → ℝ≥0∞) : Kernel ℕ ℕ := ⟨row T, measurable_of_countable _⟩

/-- The next state depends on the last one only. -/
def step (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) : Kernel (Π _ : Finset.Iic n, ℕ) ℕ :=
  (rowKernel T).comap (fun y => y ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

theorem step_apply (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) (y : Π _ : Finset.Iic n, ℕ) :
    step T n y = row T (y ⟨n, Finset.mem_Iic.2 le_rfl⟩) := rfl

theorem exists_spine {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) (p : ℕ) :
    ∃ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ ∧ HasSpineCylinders T p μ := by
  have hm : ∀ n, IsMarkovKernel (step T n) := fun n =>
    ⟨fun y => by rw [step_apply]; exact row_prob hT _⟩
  let x0 : Π _ : Finset.Iic 0, ℕ := fun _ => p
  let μ : Measure (ℕ → ℕ) := Kernel.traj (X := fun _ => ℕ) (step T) 0 x0
  have hμ : IsProbabilityMeasure μ := inferInstance
  -- the first `n + 1` states
  have start : ∀ n (y : Π _ : Finset.Iic n, ℕ),
      ∀ᵐ x ∂ Kernel.traj (X := fun _ => ℕ) (step T) n y, ∀ i (h : i ≤ n),
        x i = y ⟨i, Finset.mem_Iic.2 h⟩ := by
    intro n y
    have h1 := Kernel.traj_map_frestrictLe_apply (X := fun _ => ℕ) (κ := step T) n n y
    rw [Kernel.partialTraj_self, Kernel.id_apply] at h1
    have h2 : ∀ᵐ z ∂ (Kernel.traj (X := fun _ => ℕ) (step T) n y).map
        (Preorder.frestrictLe n), z = y := by
      rw [h1, ae_dirac_eq]; rfl
    filter_upwards [ae_of_ae_map (Preorder.measurable_frestrictLe n).aemeasurable h2]
      with x hx i hi
    exact congrFun hx ⟨i, Finset.mem_Iic.2 hi⟩
  have cylm : ∀ n (y : ℕ → ℕ), MeasurableSet {x : ℕ → ℕ | ∀ i ≤ n, x i = y i} := by
    intro n y
    have : {x : ℕ → ℕ | ∀ i ≤ n, x i = y i} = ⋂ i, ⋂ (_ : i ≤ n), {x | x i = y i} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have zero : ∀ᵐ x ∂ μ, x 0 = p := by
    filter_upwards [start 0 x0] with x hx using hx 0 le_rfl
  have next : ∀ n (y : ℕ → ℕ), μ {x | ∀ i ≤ n + 1, x i = y i} =
      μ {x | ∀ i ≤ n, x i = y i} * T (y n) (y (n + 1)) := by
    intro n y
    have hd : μ = (μ.map (Preorder.frestrictLe (π := fun _ => ℕ) n)).bind
        (Kernel.traj (X := fun _ => ℕ) (step T) n) := by
      have := Kernel.traj_map_frestrictLe_apply (X := fun _ => ℕ) (κ := step T) 0 n x0
      change _ = Measure.bind (Measure.map _ (Kernel.traj (X := fun _ => ℕ) (step T) 0 x0)) _
      rw [this, ← Kernel.comp_apply, Kernel.traj_comp_partialTraj (Nat.zero_le n)]
    conv_lhs => rw [hd]
    rw [Measure.bind_apply (cylm _ _) (Kernel.traj _ n).measurable.aemeasurable,
      lintegral_map ((Kernel.traj _ n).measurable_coe (cylm _ _))
        (Preorder.measurable_frestrictLe n)]
    have inner : ∀ x : ℕ → ℕ,
        Kernel.traj (X := fun _ => ℕ) (step T) n (Preorder.frestrictLe (π := fun _ => ℕ) n x)
          {x | ∀ i ≤ n + 1, x i = y i} =
        ({x : ℕ → ℕ | ∀ i ≤ n, x i = y i}).indicator (fun _ => T (y n) (y (n + 1))) x := by
      intro x
      set z := Preorder.frestrictLe (π := fun _ => ℕ) n x
      by_cases hx : ∀ i ≤ n, x i = y i
      · rw [indicator_of_mem (show x ∈ {x : ℕ → ℕ | ∀ i ≤ n, x i = y i} from hx)]
        have h3 : Kernel.traj (X := fun _ => ℕ) (step T) n z {x | ∀ i ≤ n + 1, x i = y i} =
            Kernel.traj (X := fun _ => ℕ) (step T) n z {x | x (n + 1) = y (n + 1)} := by
          refine measure_congr ?_
          filter_upwards [start n z] with w hw
          refine propext ⟨fun h => h _ le_rfl, fun h i hi => ?_⟩
          rcases Nat.lt_or_ge n i with h' | h'
          · obtain rfl : i = n + 1 := by omega
            exact h
          · rw [hw i h']; exact hx i h'
        have h4 := Kernel.map_traj_succ_self (X := fun _ => ℕ) (κ := step T) (a := n)
        have h5 := congrArg (fun k => k z {y (n + 1)}) h4
        simp only [Kernel.map_apply _ (measurable_pi_apply (n + 1))] at h5
        rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
          step_apply, row_singleton] at h5
        rw [h3]
        refine h5.trans ?_
        rw [show z ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y n from hx n le_rfl]
      · rw [indicator_of_notMem (show x ∉ {x : ℕ → ℕ | ∀ i ≤ n, x i = y i} from hx)]
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [start n z] with w hw h
        exact hx fun i hi => (hw i hi).symm.trans (h i (by omega))
    simp only [inner]
    rw [lintegral_indicator_const (cylm _ _), mul_comm]
  refine ⟨μ, hμ, ?_, fun xs => ?_⟩
  · exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_pi_apply 0)
      measurable_const)).1 zero
  · have set_eq : {x : ℕ → ℕ | x 0 = p ∧ ∀ i : Fin xs.length, x (i.val + 1) = xs[i]} =
        {x | ∀ i ≤ xs.length, x i = (p :: xs).getD i 0} := by
      ext x
      refine ⟨fun h i hi => ?_, fun h => ⟨h 0 (Nat.zero_le _), fun i => ?_⟩⟩
      · rcases i with _ | i
        · exact h.1
        · have := h.2 ⟨i, hi⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < xs.length from hi)]
            using this
      · have := h (i.val + 1) i.isLt
        simpa [List.getD_eq_getElem?_getD] using this
    rw [set_eq]
    induction xs using List.reverseRecOn with
    | nil =>
      rw [pathMass]
      refine (prob_compl_eq_zero_iff (cylm _ _)).1 ?_
      filter_upwards [zero] with x hx i hi
      obtain rfl : i = 0 := by simpa using hi
      simpa using hx
    | append_singleton xs q ih =>
      have hmass : ∀ (l : List ℕ) (a : ℕ), pathMass T a (l ++ [q]) =
          pathMass T a l * T ((a :: l).getD l.length 0) q := by
        intro l
        induction l with
        | nil => intro a; simp [pathMass]
        | cons b l ihl => intro a; simp [pathMass, ihl, mul_assoc]
      rw [hmass, ← ih (by
        ext x
        refine ⟨fun h i hi => ?_, fun h => ⟨h 0 (Nat.zero_le _), fun i => ?_⟩⟩
        · rcases i with _ | i
          · exact h.1
          · have := h.2 ⟨i, hi⟩
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < xs.length from hi)] using this
        · have := h (i.val + 1) i.isLt
          simpa [List.getD_eq_getElem?_getD] using this)]
      have hlen : (xs ++ [q]).length = xs.length + 1 := by simp
      have hold : ∀ i ≤ xs.length, (p :: (xs ++ [q])).getD i 0 = (p :: xs).getD i 0 := by
        intro i hi
        rw [← List.cons_append, List.getD_append _ _ _ _ (by simpa using Nat.lt_succ_of_le hi)]
      rw [hlen, next, hold _ le_rfl]
      congr 2
      · ext x
        exact forall₂_congr fun i hi => by rw [hold i hi]
      · simp [List.getD_eq_getElem?_getD]

end CriticalFK.P390
