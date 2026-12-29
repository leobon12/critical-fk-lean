import CriticalFK.P493SpatialAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Choice of a single sequence satisfying countably many eventual tests. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem diagonal_tests {Q : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, Q j n) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ n in atTop, Q (J n) n := by
  choose N hN using fun j => eventually_atTop.1 (h j)
  refine ⟨fun n => Nat.findGreatest (fun j => ∀ i ≤ j, N i ≤ n) n, ?_, ?_⟩
  · refine tendsto_atTop_atTop.2 fun j₀ =>
      ⟨j₀ + ∑ i ∈ Finset.range (j₀ + 1), N i, fun n hn => ?_⟩
    refine Nat.le_findGreatest (by omega) fun i hi => ?_
    have : N i ≤ ∑ i ∈ Finset.range (j₀ + 1), N i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hP := Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, N i ≤ n)
      (m := 0) (Nat.zero_le n) (fun i hi => by rw [Nat.le_zero.1 hi]; exact hn)
    exact hN _ n (hP _ le_rfl)

theorem diagonal_choice {A : ℕ → Type*} (a₀ : ∀ n, A n)
    (P : ℕ → (n : ℕ) → A n → Prop)
    (hP : ∀ m, ∀ᶠ n in atTop, ∃ a : A n, ∀ j ≤ m, P j n a) :
    ∃ a : ∀ n, A n, ∀ j, ∀ᶠ n in atTop, P j n (a n) := by
  obtain ⟨J, hJ, h⟩ := diagonal_tests hP
  let a : ∀ n, A n := fun n => if H : ∃ a : A n, ∀ j ≤ J n, P j n a
    then H.choose else a₀ n
  refine ⟨a, fun j => ?_⟩
  filter_upwards [h, hJ.eventually (eventually_ge_atTop j)] with n hn hj
  exact (show ∀ j ≤ J n, P j n (a n) by simp only [a, dif_pos hn]; exact hn.choose_spec) j hj

theorem spatial_mono {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    {K : Set (Set ℂ)} {ε η : ℝ} (h : SpatialNear ε K F y) (he : ε ≤ η) :
    SpatialNear η K F y := by
  have hi : ∀ {S : Set ST3.Sphere}, InsideOne ε K S → InsideOne η K S := by
    rintro S ⟨C, hC, h⟩
    exact ⟨C, hC, fun z hz => (h z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le he⟩⟩
  refine ⟨fun i s t ht p hp => (h.1 i s t ht p hp).trans_le he,
    fun t => (h.2.1 t).imp (fun ht p q hp hq => (ht p q hp hq).trans_le he) hi, ?_⟩
  obtain ⟨A, B, e, h0, h1, h2, h3⟩ := h.2.2
  exact ⟨A, B, e, h0, fun i => ⟨(h1 i).1.trans_le he,
    (h1 i).2.1.trans_le he, (h1 i).2.2.trans_le he⟩,
    fun i hi' hs => (h2 i hi' hs).imp (fun h => h.trans_le he) hi,
    fun j hj => (h3 j hj).imp (fun h => h.trans_le he) hi⟩

theorem spatial_frame_sequence (hCap : CapSphere) (D : ℕ → S08.Filling)
    (hp : ∀ n, 0 < (D n).1) (y : LoopDisk) (K : Set (Set ℂ))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ F : Frame (D n), SpatialNear ε K F y) :
    ∃ F : ∀ n, Frame (D n), ∀ ε > 0, ∀ᶠ n in atTop, SpatialNear ε K (F n) y := by
  have hdefault (n : ℕ) : Nonempty (Frame (D n)) := by
    obtain ⟨J, hJ⟩ := (hCap (D n) (hp n)).1
    obtain ⟨F, -, -⟩ := ((hCap (D n) (hp n)).2 J hJ).2.2.2
    exact ⟨F⟩
  let e : ℕ → ℝ := fun j => 1 / (j + 1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have htest (m : ℕ) : ∀ᶠ n in atTop,
      ∃ F : Frame (D n), ∀ j ≤ m, SpatialNear (e j) K F y := by
    filter_upwards [h (e m) (he m)] with n hn
    obtain ⟨F, hF⟩ := hn
    refine ⟨F, fun j hj => spatial_mono hF ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
  obtain ⟨F, hF⟩ := diagonal_choice (fun n => (hdefault n).some)
    (fun j n F => SpatialNear (e j) K F y) htest
  refine ⟨F, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hem : e m < ε := by simpa only [e, Nat.cast_add, Nat.cast_one] using hm
  exact (hF m).mono fun _ hh => spatial_mono hh hem.le

#print axioms spatial_frame_sequence
end CriticalFK.P493
