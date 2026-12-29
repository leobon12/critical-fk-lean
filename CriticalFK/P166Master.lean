import CriticalFK.P166System
import CriticalFK.P166Infinite

/-! One sample space for all levels and all steps of a family of fresh experiments whose
data are read from the past records. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical unitInterval
namespace CriticalFK.P166
open S08

variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
  [MeasurableSpace Z]

abbrev Seeds := ℕ → I
def seedLaw : Measure Seeds := Measure.infinitePi fun _ => volume
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
lemma seed_eval (n : ℕ) : seedLaw.map (fun t => t n) = volume :=
  Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) n

section sampler
variable (S : Sys W V B Z) [StandardBorelSpace W] [Nonempty W] [Countable B]
  [DiscreteMeasurableSpace B]

/-- A discrete record is drawn from the data, the continuum record and a uniform variable. -/
lemma exists_sampler (n : ℕ) (P : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : (B × Z × V) × I → W, Measurable ψ ∧ ∀ b z,
      (S.κ' z).bind (fun v => (volume : Measure I).map fun t => ψ ((b, z, v), t)) = S.κ b ∧
      ∫⁻ v, ∫⁻ t, S.score n P b (ψ ((b, z, v), t), code n (S.cells v)) ∂(volume : Measure I) ∂S.κ' z ≤
        bestCost (S.κ b) (fun j => (S.κ' z).map (fun v => code n (S.cells v)) {j}) (S.score n P b)
          + ε := by
  have hc : Measurable fun v => code n (S.cells v) := (measurable_code n).comp S.measurable_cells
  have H := fun b => by
    have := S.prob b
    exact exists_kernel (S.κ b) S.meas' S.prob' hc (S.measurable_score n P b)
      (S.score_le_one n P b) hε
  choose K hK hK1 hK2 hK3 using H
  let κ : Kernel (B × Z × V) W := ⟨fun x => K x.1 x.2, measurable_from_prod_countable_right hK⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => hK1 _ _⟩
  obtain ⟨f, hf, hf2⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨fun x => f x.1 x.2, hf, fun b z => ⟨?_, ?_⟩⟩
  · rw [← hK2 b z]
    congr 1; funext v; exact hf2 (b, z, v)
  · refine le_trans (lintegral_mono fun v => le_of_eq ?_) (hK3 b z)
    have h1 : Measurable fun t => f (b, z, v) t := hf.comp measurable_prodMk_left
    have h2 : Measurable fun w => S.score n P b (w, code n (S.cells v)) :=
      (S.measurable_score n P b).comp measurable_prodMk_right
    have h3 : (volume : Measure I).map (fun t => f (b, z, v) t) = K b (z, v) := hf2 (b, z, v)
    rw [← h3, lintegral_map h2 h1]
end sampler

section process
variable (eW : W) (b : ℕ → (ℕ → W) → B) (z : ℕ → (ℕ → V) → Z) (ψ : (B × Z × V) × I → W) (n : ℕ)

/-- The first `d` discrete records at the level `n`. -/
def recs : ℕ → (ℕ → V × Seeds) → ℕ → W
  | 0, _ => fun _ => eW
  | d + 1, y => Function.update (recs d y) d
      (ψ ((b d (recs d y), z d (fun i => (y i).1), (y d).1), (y d).2 n))

def rec' (y : ℕ → V × Seeds) (d : ℕ) : W := recs eW b z ψ n (d + 1) y d

def draw (d : ℕ) (p : (ℕ → V × Seeds) × (V × Seeds)) : W :=
  ψ ((b d (recs eW b z ψ n d p.1), z d (fun i => (p.1 i).1), p.2.1), p.2.2 n)

omit [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B] [MeasurableSpace Z] in
lemma recs_eq (y : ℕ → V × Seeds) (d : ℕ) :
    recs eW b z ψ n d y = trunc eW d (rec' eW b z ψ n y) := by
  induction d with
  | zero => funext j; simp [recs, trunc]
  | succ d ih =>
    rw [trunc_succ, ← ih]
    simp [recs, rec']

omit [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B] [MeasurableSpace Z] in
lemma recs_trunc (hz : PastDependent z) (e : V × Seeds) (y : ℕ → V × Seeds) (d : ℕ) :
    ∀ d' ≤ d, recs eW b z ψ n d' (trunc e d y) = recs eW b z ψ n d' y := by
  intro d' hd
  induction d' with
  | zero => rfl
  | succ d' ih =>
    simp only [recs]
    rw [ih (by omega), trunc_apply e (show d' < d by omega)]
    rw [hz d' (fun i => (trunc e d y i).1) (fun i => (y i).1) fun j hj => by
      rw [trunc_apply e (show j < d by omega)]]

omit [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B] [MeasurableSpace Z] in
lemma rec_eq_draw (hz : PastDependent z) (e : V × Seeds) (y : ℕ → V × Seeds) (d : ℕ) :
    rec' eW b z ψ n y d = draw eW b z ψ n d (trunc e d y, y d) := by
  unfold draw rec'
  simp only [recs, Function.update_self]
  rw [recs_trunc eW b z ψ n hz e y d d le_rfl, hz d (fun i => (trunc e d y i).1) (fun i => (y i).1)
    fun j hj => by rw [trunc_apply e hj]]

variable (hb : ∀ i, Measurable (b i)) (hz : ∀ i, Measurable (z i)) (hψ : Measurable ψ)
include hb hz hψ

lemma measurable_recs (d : ℕ) : Measurable (recs eW b z ψ n d) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    have h1 : Measurable fun y : ℕ → V × Seeds => (y d).2 n :=
      (measurable_pi_apply n).comp (measurable_snd.comp (measurable_pi_apply d))
    have h2 : Measurable fun y : ℕ → V × Seeds => (y d).1 := measurable_fst.comp (measurable_pi_apply d)
    have h3 : Measurable fun (y : ℕ → V × Seeds) (i : ℕ) => (y i).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (measurable_update_pair d).comp (ih.prodMk (hψ.comp
      ((((hb d).comp ih).prodMk (((hz d).comp h3).prodMk h2)).prodMk h1)))

lemma measurable_draw (d : ℕ) : Measurable (draw eW b z ψ n d) := by
  have h1 : Measurable fun p : (ℕ → V × Seeds) × (V × Seeds) => p.2.2 n :=
    (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun (p : (ℕ → V × Seeds) × (V × Seeds)) (i : ℕ) => (p.1 i).1 :=
    Measurable.of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  exact hψ.comp ((((hb d).comp ((measurable_recs eW b z ψ n hb hz hψ d).comp measurable_fst)).prodMk
    (((hz d).comp h3).prodMk (measurable_fst.comp measurable_snd))).prodMk h1)

lemma measurable_rec : Measurable (rec' eW b z ψ n) :=
  Measurable.of_eval fun d =>
    (measurable_pi_apply d).comp (measurable_recs eW b z ψ n hb hz hψ (d + 1))
end process

end CriticalFK.P166
