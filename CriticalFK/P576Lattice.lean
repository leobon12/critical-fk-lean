import CriticalFK.P393
import CriticalFK.P576Levels

/-! The position of the raw walk at the start of a window has a bounded density at the lattice
scale, uniformly in the letters before. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open S08 P574

abbrev Plane := Fin 2 → ℝ

lemma low_mono' (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : lowAt (2*j+1) r ≤ lowAt j r := by
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hr)
  unfold S20.windowInner
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

lemma measurable_walk (k : ℕ) (a : Fin 2) : Measurable (fun x : ℕ → RawMove => walk x k a) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable (fun m : RawMove => moveCoord m a)).comp (measurable_pi_apply i)

lemma walk_mass {j : ℕ} : ∃ C r₀ : ℝ, 0 < C ∧ 1 < r₀ ∧ ∀ r ≥ r₀, ∀ z : Fin 2 → ℤ,
    raw {y | ∀ a, walk y (lowAt j r - lowAt (2*j+1) r) a = z a} ≤
      ENNReal.ofReal (C / (perAt r)^2) := by
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  obtain ⟨C,r₀,hC,hr₀,h⟩ := P393.RawJointUpperMass_of P73.E3_3_of (1 / (4*((j:ℝ)+1))) 1 (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]))
  refine ⟨C,max r₀ (8*((j:ℝ)+1)),hC,lt_max_of_lt_left hr₀,fun r hr z => ?_⟩
  have hr1 : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr2 : 8*((j:ℝ)+1) ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  set n := lowAt j r - lowAt (2*j+1) r with hn
  have h1 : r/((j:ℝ)+1) < lowAt j r + 1 := by
    have := Nat.lt_floor_add_one (S20.windowInner j * r)
    unfold lowAt; unfold S20.windowInner at *
    calc _ = 1 / ((j:ℝ)+1) * r := by ring
      _ < _ := this
  have h2 : (lowAt (2*j+1) r : ℝ) ≤ r/(2*((j:ℝ)+1)) := by
    refine (Nat.floor_le (by unfold S20.windowInner; positivity)).trans (le_of_eq ?_)
    unfold S20.windowInner; push_cast; field_simp; ring
  have h3 : (lowAt j r : ℝ) ≤ r := by
    refine (Nat.floor_le (by unfold S20.windowInner; positivity)).trans ?_
    refine mul_le_of_le_one_left hr0.le ?_
    unfold S20.windowInner
    rw [div_le_one hj]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hhalf : r/((j:ℝ)+1) = 2*(r/(2*((j:ℝ)+1))) := by field_simp
  have hquart : r/(2*((j:ℝ)+1)) = 2*(r/(4*((j:ℝ)+1))) := by field_simp; ring
  have hone : 2 ≤ r/(4*((j:ℝ)+1)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hle : lowAt (2*j+1) r ≤ lowAt j r := by
    have : (lowAt (2*j+1) r : ℝ) < lowAt j r + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hnr : (n:ℝ) = lowAt j r - lowAt (2*j+1) r := by rw [hn, Nat.cast_sub hle]
  have hb := h r hr1 n (by rw [hnr, one_div_mul_eq_div]; linarith)
    (by rw [hnr, one_mul]; linarith [(Nat.cast_nonneg (lowAt (2*j+1) r) : (0:ℝ) ≤ _)]) z
  refine le_trans (le_of_eq ?_) hb
  have hr' : raw.map (fun (x : ℕ → RawMove) (i : Fin n) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde n := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  rw [← hr', Measure.map_apply (by fun_prop) .of_discrete]
  congr 1
  ext y
  simp only [mem_ofPred_eq, preimage_ofPred_eq]
  refine forall_congr' fun a => ?_
  have : S20.integerHeight (fun i : Fin n => y i.val) n a = walk y n a := by
    unfold S20.integerHeight walk moveCoord
    rw [← Fin.sum_univ_eq_sum_range (fun i => if (y i).1 = (if a = 0 then F14.Side.left else F14.Side.right)
      then (y i).2 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases a <;> simp [i.isLt]
  rw [this]

/-- The square of side `1/P` with lower corner `z/P`. -/
def cell (P : ℝ) (z : Fin 2 → ℤ) : Set Plane := {x | ∀ a, ⌊P * x a⌋ = z a}

lemma cell_volume {P : ℝ} (hP : 0 < P) (z : Fin 2 → ℤ) :
    volume (cell P z) = ENNReal.ofReal (1 / P^2) := by
  have : cell P z = Set.pi univ fun a => Ico ((z a : ℝ)/P) (((z a : ℝ)+1)/P) := by
    ext x
    simp only [cell, mem_ofPred_eq, Set.mem_pi, mem_univ, true_imp_iff, Int.floor_eq_iff, mem_Ico]
    refine forall_congr' fun a => ?_
    rw [div_le_iff₀ hP, lt_div_iff₀ hP, mul_comm]
  rw [this, Real.volume_pi_Ico]
  simp only [← sub_div, add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

lemma cell_measurable (P : ℝ) (z : Fin 2 → ℤ) : MeasurableSet (cell P z) := by
  unfold cell
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun a =>
    (show Measurable fun x : Plane => ⌊P * x a⌋ from
      Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply a))) (measurableSet_singleton _)

/-- A lattice sum is at most an integral of the thicker set. -/
lemma lattice_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {P : ℝ} (hP : 0 < P)
    (W D : Set (Plane × X)) (hD : MeasurableSet D)
    (h : ∀ (x y : Plane) (w : X), (y,w) ∈ W → (∀ a, |x a - y a| ≤ 1/P) → (x,w) ∈ D) :
    ENNReal.ofReal (1/P^2) * ∑' z : Fin 2 → ℤ, μ {w | ((fun a => (z a : ℝ)/P),w) ∈ W} ≤
      ((volume : Measure Plane).prod μ) D := by
  rw [Measure.prod_apply hD, ← ENNReal.tsum_mul_left]
  have hcov : (univ : Set Plane) = ⋃ z : Fin 2 → ℤ, cell P z := by
    ext x; simp only [mem_univ, mem_iUnion, true_iff]; exact ⟨fun a => ⌊P * x a⌋,fun _ => rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint (cell P)) := by
    intro z z' hz
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h1 h2 => hz (funext fun a => (h1 a).symm.trans (h2 a))
  rw [← setLIntegral_univ, hcov, lintegral_iUnion (cell_measurable P) hdis]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← cell_volume hP z, mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono' (cell_measurable P z) fun x hx => measure_mono fun w hw => ?_
  refine h x _ w hw fun a => ?_
  have h1 := Int.floor_eq_iff.mp (hx a)
  have h2 : x a - (z a : ℝ)/P = (P * x a - z a)/P := by field_simp
  rw [h2, abs_div, abs_of_pos hP]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [h1.1],by linarith [h1.2]⟩) hP.le

end CriticalFK.P576
