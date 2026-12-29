import CriticalFK.P491RingLimits
import CriticalFK.P491RFace

/-! The two perimeter counts and the cyclic parameter have the same limiting rank. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P491
open S48 F14 I01

lemma R.ct_split (w : List Bool) {m : ℕ} (hm : m ≤ w.length) :
    R.ct w true m + R.ct w false m = m := by
  induction m with
  | zero => simp [R.ct_zero]
  | succ m ih =>
    rw [R.ct_succ true ⟨m,hm⟩,R.ct_succ false ⟨m,hm⟩]
    have ih := ih (by omega)
    cases hw : w[m] <;> simp only [hw,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] <;> omega

lemma run_length (side : Side) (runs : List ℕ) :
    (runWord side runs).length = runs.length + runs.sum := by
  have hh := R.ct_split (runWord side runs) le_rfl
  rw [R.run_true,R.run_false] at hh
  exact hh.symm

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
  {𝒱 : Ultrafilter ℕ}

lemma ring_parameter_limit (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d)
    {side : ℕ → Side} {runs : ℕ → List ℕ}
    (hr : ∀ᶠ n in 𝒱, (L.word n)[L.step j n]? = some (.face (side n) (runs n)))
    (hlen : ∀ᶠ n in 𝒱, 0 < (runs n).length)
    (k : ∀ n, Fin (runWord (side n) (runs n)).length) (p : ℕ → unitInterval)
    {ρ : ℝ}
    (hρ : Tendsto (fun n => (R.ct (runWord (side n) (runs n)) true ((k n).val+1) : ℝ) /
      (runs n).length) 𝒱 (𝓝 ρ)) :
    Tendsto (fun n => ((k n).val + (p n : ℝ)) / (runWord (side n) (runs n)).length) 𝒱 (𝓝 ρ) := by
  obtain ⟨_,hnum,hsum,_⟩ := jump_face_limits hL h𝒱 hj hr
  have hd := piece_perimeter_pos hL.2.2.2.1 hj
  have hf : Tendsto (fun n => (R.ct (runWord (side n) (runs n)) false ((k n).val+1) : ℝ) /
      (runs n).length) 𝒱 (𝓝 ρ) := by
    have hh := (jump_ring_rank_limit hL h𝒱 hj hr hlen
      (.of_forall fun n => (k n).isLt)).add hρ
    rw [zero_add] at hh
    exact hh.congr fun n => sub_add_cancel _ _
  have hw : Tendsto (fun n => ((runWord (side n) (runs n)).length : ℝ) / L.size n)
      𝒱 (𝓝 (2*d.perimeter)) := by
    have hh := hnum.add hsum
    rw [← two_mul] at hh
    exact hh.congr fun n => by rw [run_length,Nat.cast_add]; ring
  have hi : Tendsto (fun n => 1 / ((runWord (side n) (runs n)).length : ℝ)) 𝒱 (𝓝 0) := by
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (size_lim hL)).mono_left h𝒱).div hw (by positivity)
    rw [zero_div] at hh
    refine hh.congr fun n => ?_
    have hP : (L.size n : ℝ) ≠ 0 := (zero_lt_one.trans (size_one hL n)).ne'
    simp only [Pi.div_apply]
    field_simp
  have hm : Tendsto (fun n => (((k n).val+1 : ℕ) : ℝ) / L.size n)
      𝒱 (𝓝 (2*ρ*d.perimeter)) := by
    have hh := (hρ.add hf).mul hnum
    rw [← two_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hlen] with n hn
    have hN : ((runs n).length : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hc : (R.ct (runWord (side n) (runs n)) true ((k n).val+1) : ℝ) +
      R.ct (runWord (side n) (runs n)) false ((k n).val+1) = ((k n).val+1 : ℕ) := by
      exact_mod_cast R.ct_split (runWord (side n) (runs n)) (k n).isLt
    rw [← hc]
    field_simp
  have hm' := hm.div hw (show 2*d.perimeter ≠ 0 by positivity)
  have hval : 2*ρ*d.perimeter/(2*d.perimeter) = ρ := by field_simp
  rw [hval] at hm'
  have hm' : Tendsto (fun n => (((k n).val+1 : ℕ) : ℝ) /
      (runWord (side n) (runs n)).length) 𝒱 (𝓝 ρ) := hm'.congr fun n => by
    have hP : (L.size n : ℝ) ≠ 0 := (zero_lt_one.trans (size_one hL n)).ne'
    simp only [Pi.div_apply]
    field_simp
  have hp : Tendsto (fun n => (p n : ℝ) / (runWord (side n) (runs n)).length) 𝒱 (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (p n).property.1 (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (p n).property.2 (Nat.cast_nonneg _)) hi
  have hh := (hm'.sub hi).add hp
  rw [sub_zero,add_zero] at hh
  exact hh.congr fun n => by push_cast; ring

end CriticalFK.P491
