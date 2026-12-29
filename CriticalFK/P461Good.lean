import CriticalFK.P461Wind
import CriticalFK.P461Time

/-! P461, part 4: the deterministic facts about the trunk and the loops, and the run of one loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint Complex
open scoped NNReal
namespace CriticalFK.P461
open S05 S44

/-- What is used of the field `h` (true almost surely). -/
structure Good (h : HField) : Prop where
  cont : Continuous (trunkAt h)
  inj : Function.Injective (trunkAt h)
  zero : trunkAt h 0 = 0
  im : ∀ u, 0 ≤ (trunkAt h u).im
  tend : Tendsto (fun u => ‖trunkAt h u‖) atTop atTop
  real : interior {u | (trunkAt h u).im = 0} = ∅
  jor : ∀ n, Met h n → Jor (filling h n) (loopChart h n)
  pos : ∀ n, Met h n → closure (filling h n) ⊆ {z | 0 < z.im}
  disj : ∀ n m, Met h n → Met h m → n ≠ m → Disjoint (closure (filling h n)) (closure (filling h m))
  fin : ∀ R ε : ℝ, 0 < ε → {n | Met h n ∧ (closure (filling h n) ∩ closedBall 0 R).Nonempty ∧
    ε < diam (closure (filling h n))}.Finite
  off : ∀ n, Met h n → ∀ u, trunkAt h u ∉ filling h n
  thin : ∀ n, Met h n → interior {u | trunkAt h u ∈ ring h n} = ∅

/-! ### The circle -/

theorem circle_inj {a : ℂ} (ha : ‖a‖ = 1) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    InjOn (fun q : ℝ => S04.circleFrom a (k * q)) (Ico 0 1) := by
  intro q hq r hr he
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  have h1 := mul_left_cancel₀ ha0 he
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : (k : ℝ) * q = k * r + m := by
    have h3 : ((2 * Real.pi * (k * q) : ℝ) : ℂ) * I = ((2 * Real.pi * (k * r + m) : ℝ) : ℂ) * I := by
      rw [hm]; push_cast; ring
    have h4 := Complex.ofReal_injective (mul_right_cancel₀ I_ne_zero h3)
    exact mul_left_cancel₀ (by positivity) h4
  have h5 : |(m : ℝ)| < 1 := by
    rw [abs_lt]
    rcases hk with rfl | rfl <;> push_cast at h2 <;> constructor <;> linarith [hq.1, hq.2, hr.1, hr.2]
  have h6 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [h6] at h2
  rcases hk with rfl | rfl <;> push_cast at h2 <;> linarith

theorem circle_img {a : ℂ} (ha : ‖a‖ = 1) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    (fun q : ℝ => S04.circleFrom a (k * q)) '' Icc 0 1 = sphere 0 1 := by
  apply subset_antisymm
  · rintro _ ⟨q, -, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (norm_circleFrom ha _)
  · intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
    set t := arg (ζ / a) / (2 * Real.pi) with ht
    have h1 : ζ = S04.circleFrom a t := by
      have h2 : ‖ζ / a‖ = 1 := by rw [norm_div, hζ, ha, div_one]
      have h3 := Complex.norm_mul_exp_arg_mul_I (ζ / a)
      rw [h2, ofReal_one, one_mul] at h3
      rw [circleFrom_eq, ht, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), h3, mul_div_cancel₀ _ ha0]
    refine ⟨Int.fract (k * t), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    show S04.circleFrom a (k * Int.fract (k * t)) = ζ
    rw [h1, circleFrom_eq, circleFrom_eq]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(k * ⌊(k : ℝ) * t⌋), ?_⟩
    have hf : Int.fract ((k : ℝ) * t) = k * t - ⌊(k : ℝ) * t⌋ := rfl
    rw [hf]
    rcases hk with rfl | rfl <;> push_cast <;> ring

theorem primePreimage_spec {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) {p : ℂ} (hp : p ∈ frontier U) :
    ‖primePreimage φ p‖ = 1 ∧ φ (primePreimage φ p) = p := by
  have hone : ‖(1 : ℂ)‖ = 1 := norm_one
  refine ⟨norm_circleFrom hone _, ?_⟩
  set S : Set ℝ := {a | a ∈ Icc 0 1 ∧ φ (S04.circleFrom 1 a) = p} with hS
  have hc : ContinuousOn (fun a => φ (S04.circleFrom 1 a)) (Icc 0 1) := h.cont.comp (continuous_circleFrom 1).continuousOn
    fun a _ => mem_closedBall_zero_iff.2 (norm_circleFrom hone a).le
  have hcl : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : S.Nonempty := by
    rw [h.frontier_eq] at hp
    obtain ⟨ζ, hζ, rfl⟩ := hp
    rw [← circle_img hone (Or.inl rfl)] at hζ
    obtain ⟨q, hq, rfl⟩ := hζ
    exact ⟨q, hq, by simp⟩
  exact (hcl.csInf_mem hne ⟨0, fun a ha => ha.1.1⟩).2

/-! ### One loop -/

theorem turn_or (h : HField) (n : ℕ) : turn h n = 1 ∨ turn h n = -1 := by
  unfold turn; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- The point of the circle where the run of the loop `n` starts. -/
def startPt (h : HField) (n : ℕ) : ℂ := primePreimage (loopChart h n) (trunkAt h (contact h n))

theorem loopRun_eq (h : HField) (n : ℕ) (q : ℝ) :
    loopRun h n q = loopChart h n (S04.circleFrom (startPt h n) (turn h n * q)) := rfl

namespace Good
variable {h : HField} (H : Good h) {n : ℕ} (hn : Met h n)
include H hn

theorem contact_mem : trunkAt h (contact h n) ∈ ring h n :=
  (isClosed_frontier.preimage H.cont).csInf_mem hn.2 (OrderBot.bddBelow _)

omit H hn in
theorem ring_sub : ring h n ⊆ closure (filling h n) := frontier_subset_closure

theorem contact_pos : 0 < contact h n := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := H.pos n hn (ring_sub (H.contact_mem hn))
  rw [h0, H.zero] at h1
  simp at h1

theorem startPt_norm : ‖startPt h n‖ = 1 := (primePreimage_spec (H.jor n hn) (H.contact_mem hn)).1
theorem startPt_eq : loopChart h n (startPt h n) = trunkAt h (contact h n) :=
  (primePreimage_spec (H.jor n hn) (H.contact_mem hn)).2

theorem loopRun_continuous : Continuous (loopRun h n) := by
  refine continuousOn_univ.1 ((H.jor n hn).cont.comp ((continuous_circleFrom (startPt h n)).comp
    (by fun_prop : Continuous fun q : ℝ => (turn h n : ℝ) * q)).continuousOn fun q _ => ?_)
  exact mem_closedBall_zero_iff.2 (norm_circleFrom (H.startPt_norm hn) _).le

theorem loopRun_zero : loopRun h n 0 = trunkAt h (contact h n) := by
  rw [loopRun_eq, mul_zero, circleFrom_eq]
  simp [H.startPt_eq hn]

theorem loopRun_one : loopRun h n 1 = trunkAt h (contact h n) := by
  rw [← H.loopRun_zero hn, loopRun_eq, loopRun_eq]
  congr 1
  rw [circleFrom_eq, circleFrom_eq]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨turn h n, by push_cast; ring⟩

theorem loopRun_injOn : InjOn (loopRun h n) (Ico 0 1) :=
  (H.jor n hn).inj.comp (circle_inj (H.startPt_norm hn) (turn_or h n)) fun q _ =>
    mem_closedBall_zero_iff.2 (norm_circleFrom (H.startPt_norm hn) _).le

theorem loopRun_image : loopRun h n '' Icc 0 1 = ring h n := by
  have : loopRun h n = loopChart h n ∘ fun q : ℝ => S04.circleFrom (startPt h n) (turn h n * q) := rfl
  rw [this, image_comp, circle_img (H.startPt_norm hn) (turn_or h n)]
  exact (H.jor n hn).frontier_eq.symm

theorem loopRun_mem (q : ℝ) : loopRun h n q ∈ ring h n := by
  unfold ring
  rw [(H.jor n hn).frontier_eq]
  exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_circleFrom (H.startPt_norm hn) _))

theorem loopRun_winds {z : ℂ} (hz : z ∈ filling h n) : Winds (fun q : ℝ≥0 => loopRun h n q) 0 1 z (turn h n) :=
  winds_circle (H.jor n hn) (H.startPt_norm hn) _ hz

omit hn in
theorem sep : Sep h := fun n m hn hm he => by
  by_contra hne
  exact disjoint_left.1 (H.disj n m hn hm hne) (ring_sub (H.contact_mem hn)) (ring_sub (he ▸ H.contact_mem hm))

end Good
end CriticalFK.P461
