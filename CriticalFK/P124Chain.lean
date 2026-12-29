import AllChargeCovariance.PlaneGlueMetric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! P124, part 2. Chains with intermediate points in a countable dense set. The cheapest chain is a
Borel function of the steps, and it is a metric if every step is continuous near the diagonal. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open AllChargeCovariance.Plane
namespace CriticalFK.P124

variable {X ι : Type*}

/-- Chains with `n` intermediate points `q j`. -/
def ch (q : ℕ → X) (e : ι → X → X → ℝ≥0∞) : ℕ → X → X → ℝ≥0∞
  | 0 => fun x y => ⨅ b, e b x y
  | n + 1 => fun x y => ⨅ (b : ι) (j : ℕ), e b x (q j) + ch q e n (q j) y

theorem ch_succ_le (q : ℕ → X) (e : ι → X → X → ℝ≥0∞) (n : ℕ) (b : ι) (j : ℕ) (x y : X) :
    ch q e (n + 1) x y ≤ e b x (q j) + ch q e n (q j) y :=
  (iInf_le _ b).trans (iInf_le _ j)

def chInf (q : ℕ → X) (e : ι → X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := ⨅ n, ch q e n x y

variable {q : ℕ → X} {e e' : ι → X → X → ℝ≥0∞}

theorem measurable_chInf [Countable ι] {K : Type*} [MeasurableSpace K] {e : K → ι → X → X → ℝ≥0∞}
    (he : ∀ b x y, Measurable fun k => e k b x y) (x y : X) : Measurable fun k => chInf q (e k) x y := by
  have h : ∀ n x y, Measurable fun k => ch q (e k) n x y := by
    intro n
    induction n with
    | zero => exact fun x y => Measurable.iInf fun b => he b x y
    | succ n ih => exact fun x y => Measurable.iInf fun b => Measurable.iInf fun j => (he b x _).add (ih _ y)
  exact Measurable.iInf fun n => h n x y

theorem chInf_le (b : ι) (x y : X) : chInf q e x y ≤ e b x y :=
  (iInf_le _ 0).trans (iInf_le _ b)

theorem chInf_step (b : ι) (j : ℕ) (x y : X) : chInf q e x y ≤ e b x (q j) + chInf q e (q j) y := by
  unfold chInf
  rw [ENNReal.add_iInf]
  exact le_iInf fun n => (iInf_le _ (n + 1)).trans (ch_succ_le q e n b j x y)

theorem chInf_mono (h : ∀ b x y, e b x y ≤ e' b x y) (x y : X) : chInf q e x y ≤ chInf q e' x y := by
  refine iInf_mono fun n => ?_
  induction n generalizing x with
  | zero => exact iInf_mono fun b => h b x y
  | succ n ih => exact iInf₂_mono fun b j => add_le_add (h b _ _) (ih _)

theorem le_chInf {E : X → X → ℝ≥0∞} (hE : Tri E) (h : ∀ b x y, E x y ≤ e b x y) (x y : X) :
    E x y ≤ chInf q e x y := by
  refine le_iInf fun n => ?_
  induction n generalizing x with
  | zero => exact le_iInf fun b => h b x y
  | succ n ih => exact le_iInf₂ fun b j => (hE _ (q j) _).trans (add_le_add (h b _ _) (ih _))

/-- Two steps through an arbitrary point can be moved to a point of the dense set. -/
def Movable (q : ℕ → X) (e : ι → X → X → ℝ≥0∞) : Prop :=
  ∀ b b' x y z, ∀ ε : ℝ≥0∞, 0 < ε → ∃ j, e b x (q j) + e b' (q j) z ≤ e b x y + e b' y z + ε

theorem chInf_tri (H : Movable q e) : Tri (chInf q e) := by
  have h0 : ∀ m b x y z, chInf q e x z ≤ e b x y + ch q e m y z := by
    intro m
    cases m with
    | zero =>
      intro b x y z
      simp only [ch, ENNReal.add_iInf]
      refine le_iInf fun b' => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨j, hj⟩ := H b b' x y z ε (by exact_mod_cast hε)
      exact ((chInf_step b j x z).trans (add_le_add le_rfl (chInf_le b' _ _))).trans hj
    | succ m =>
      intro b x y z
      simp only [ch, ENNReal.add_iInf]
      refine le_iInf fun b' => le_iInf fun i => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨j, hj⟩ := H b b' x y (q i) ε (by exact_mod_cast hε)
      have h1 : chInf q e (q j) z ≤ e b' (q j) (q i) + ch q e m (q i) z :=
        (iInf_le _ (m + 1)).trans (ch_succ_le q e m b' i _ z)
      calc chInf q e x z ≤ e b x (q j) + (e b' (q j) (q i) + ch q e m (q i) z) :=
            (chInf_step b j x z).trans (add_le_add le_rfl h1)
        _ = (e b x (q j) + e b' (q j) (q i)) + ch q e m (q i) z := (add_assoc _ _ _).symm
        _ ≤ (e b x y + e b' y (q i) + ε) + ch q e m (q i) z := add_le_add hj le_rfl
        _ = _ := by ring
  have h1 : ∀ b x y z, chInf q e x z ≤ e b x y + chInf q e y z := fun b x y z => by
    conv_rhs => rw [chInf, ENNReal.add_iInf]
    exact le_iInf fun m => h0 m b x y z
  intro x y z
  conv_rhs => rw [chInf, ENNReal.iInf_add]
  refine le_iInf fun n => ?_
  induction n generalizing x with
  | zero => simp only [ch, ENNReal.iInf_add]; exact le_iInf fun b => h1 b x y z
  | succ n ih =>
    simp only [ch, ENNReal.iInf_add]
    refine le_iInf fun b => le_iInf fun j => (h1 b x (q j) z).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (ih _)

/-- Steps which are metrics on open sets, continuous near the diagonal, are movable. -/
theorem movable_of [TopologicalSpace X] (hq : DenseRange q) (B : ι → Set X)
    (h1 : ∀ b, Tri (e b)) (h2 : ∀ b x y, e b x y = e b y x)
    (h3 : ∀ b x y, e b x y ≠ ∞ → x ∈ B b ∧ y ∈ B b)
    (h4 : ∀ b, ∀ y ∈ B b, Tendsto (e b y) (𝓝 y) (𝓝 0)) : Movable q e := by
  intro b b' x y z ε hε
  by_cases hx : e b x y = ∞
  · exact ⟨0, by rw [hx]; simp⟩
  by_cases hz : e b' y z = ∞
  · exact ⟨0, by rw [hz]; simp⟩
  have hy := (h3 _ _ _ hx).2
  have hy' := (h3 _ _ _ hz).1
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h5 := ((h4 b y hy).eventually (gt_mem_nhds hε2)).and ((h4 b' y hy').eventually (gt_mem_nhds hε2))
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.1 h5
  obtain ⟨j, hjV⟩ := hq.exists_mem_open hVo ⟨y, hyV⟩
  refine ⟨j, ?_⟩
  obtain ⟨a1, a2⟩ := hV hjV
  calc e b x (q j) + e b' (q j) z ≤ (e b x y + e b y (q j)) + (e b' (q j) y + e b' y z) :=
        add_le_add (h1 b _ _ _) (h1 b' _ _ _)
    _ ≤ (e b x y + ε / 2) + (ε / 2 + e b' y z) := by
        rw [h2 b' (q j) y]; exact add_le_add (add_le_add le_rfl a1.le) (add_le_add a2.le le_rfl)
    _ = e b x y + e b' y z + (ε / 2 + ε / 2) := by ring
    _ = _ := by rw [ENNReal.add_halves]

end CriticalFK.P124
