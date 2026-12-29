import CriticalFK.P82Window
import CriticalFK.P82Density
import CriticalFK.P82Slutsky
import CriticalFK.P71Exponential

/-! U3.scaling from the critical coefficient, the volume limit and its local form. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace CriticalFK.P82
open S03

/-- All lattice masses at once, uniformly over the window. -/
lemma mass_W (h : CriticalFK.S03.E3_8) {a b eps : ℝ} (ha : 0 < a) (hab : a < b)
    (heps : 0 < eps) : ∀ᶠ p : ℕ × ℕ in W a b, ∀ j : ℤ, j % 2 = (p.2:ℤ) % 2 →
      |p.1*volumeMass p.2 j-d (p.2/B p.1) (j/(2*(p.1:ℝ)))| ≤ eps := by
  let M : ℝ := π^2/(4*a^2)
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨P, hP, hh⟩ := h (eps/(2*M)) (by positivity)
  let δ : ℝ := min (1/2) (eps*a^2/128)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hr := (rv_tendsto ha hab).eventually (Metric.ball_mem_nhds 1 hδ)
  filter_upwards [hr, pos_W ha, mem_W a b, (snd_W (b := b) ha).eventually (eventually_ge_atTop P)]
    with ⟨n, k⟩ hr ⟨hn, hB, h3, h4, hk0⟩ hw hk j hj
  simp only at hn hB h3 h4 hk0 hk hj ⊢
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < v k := (P70.units_positive k (hP.trans hk)).2
  have hs : a ≤ (k:ℝ)/B n := hw.1
  have hs0 : 0 < (k:ℝ)/B n := ha.trans_le hs
  generalize hsd : (k:ℝ)/B n = s at hs hs0 ⊢
  have hrv : rv (n,k) = v k*(16*s^2*n)/π^2 := by simp only [rv, hsd]
  rw [Real.dist_eq, hrv] at hr
  generalize hρ : v k*(16*s^2*n)/π^2 = ρ at hr
  have hr1 := abs_le.1 (hr.le.trans (min_le_left _ _))
  have hr2 : |ρ-1| ≤ eps*a^2/128 := hr.le.trans (min_le_right _ _)
  have hρ0 : 0 < ρ := by linarith [hr1.1]
  have hm : 0 < 2*(n:ℝ)*v k := by positivity
  have hmρ : π^2/(8*(2*(n:ℝ)*v k)) = s^2/ρ := by rw [← hρ]; field_simp; ring
  have hmM : 2*(n:ℝ)*v k ≤ M := by
    have he : 2*(n:ℝ)*v k = ρ*(π^2/(8*s^2)) := by rw [← hρ]; field_simp; ring
    have h5 : ρ*(π^2/(8*s^2)) ≤ 2*(π^2/(8*a^2)) := by
      have : ρ ≤ 2 := by linarith [hr1.2]
      gcongr
    rw [he]
    refine h5.trans (le_of_eq ?_)
    dsimp [M]; field_simp; ring
  have h1 : |2*(n:ℝ)*v k*(volumeMass k j/(2*v k)-S03.h (v k*j))| ≤ eps/2 := by
    rw [abs_mul, abs_of_pos hm]
    refine (mul_le_mul hmM (hh k hk j hj) (abs_nonneg _) hM.le).trans (le_of_eq ?_)
    field_simp
  have hy : v k*(j:ℝ) = 2*(n:ℝ)*v k*((j:ℝ)/(2*n)) := by field_simp
  have h2 : |2*(n:ℝ)*v k*S03.h (v k*j)-d s (j/(2*(n:ℝ)))| ≤ eps/2 := by
    rw [hy, h_scale hm, hmρ, d_eq]
    refine (dd_div (by positivity) (by linarith [hr1.1]) (by linarith [hr1.2]) _).trans ?_
    calc 64*|ρ-1|/s^2 ≤ 64*(eps*a^2/128)/a^2 := by gcongr
      _ = eps/2 := by field_simp; norm_num
  have h5 := abs_add_le (2*(n:ℝ)*v k*(volumeMass k j/(2*v k)-S03.h (v k*j)))
    (2*(n:ℝ)*v k*S03.h (v k*j)-d s (j/(2*(n:ℝ))))
  have h6 : 2*(n:ℝ)*v k*(volumeMass k j/(2*v k)-S03.h (v k*j)) +
      (2*(n:ℝ)*v k*S03.h (v k*j)-d s (j/(2*(n:ℝ)))) =
      n*volumeMass k j-d s (j/(2*(n:ℝ))) := by field_simp; ring
  rw [h6] at h5
  linarith

/-- The central window is a relatively small window. -/
lemma central_W {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℕ in W a b, ∀ l : ℕ, centralWindow p.2 l → |(l:ℝ)/p.2-1| ≤ δ := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pos_W ha, (snd_W (b := b) ha).eventually (ht.eventually (gt_mem_nhds hδ))]
    with p ⟨_, _, _, _, hk⟩ hlt l hl
  have he : (p.2:ℝ)^(3/4:ℝ) = (p.2:ℝ)^(-(1/4):ℝ)*p.2 := by
    nth_rw 3 [← rpow_one (p.2:ℝ)]
    rw [← rpow_add hk]; norm_num
  unfold centralWindow at hl
  rw [he] at hl
  rw [div_sub_one hk.ne', abs_div, abs_of_pos hk, div_le_iff₀ hk]
  refine hl.trans ?_
  gcongr

lemma scaled_law (k : ℕ) {x : ℝ} (hv : v k ≠ 0) :
    scaledVolumeLaw k x = (scaledVolumeLaw k (v k)).map (fun y => y*(x/v k)) := by
  unfold scaledVolumeLaw
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr 1
  funext D
  simp only [Function.comp_apply]
  field_simp

lemma limit_law (h : CriticalFK.S03.E3_7) {s : ℝ} (hs : 0 < s) :
    (inverseExponentialLaw (π/sqrt 8)).map (fun y => y*(8*s^2/π^2)) =
      inverseExponentialLaw s := by
  have hm : Measurable fun u : ℝ => π^2/(8*u) := by fun_prop
  rw [← h.2.2.1, Measure.map_map (by fun_prop) hm, ← P71.exponential_map hs]
  congr 1
  funext u
  simp only [Function.comp_apply]
  by_cases hu : u = 0
  · simp [hu]
  · field_simp

lemma weak_scaling (h : CriticalFK.S03.E3_7) (k : ℕ → ℕ) {s : ℝ} (hs : 0 < s)
    (hk : Tendsto (fun n => k n/B n) atTop (𝓝 s)) :
    WeakLimit (fun n => scaledVolumeLaw (k n) (1/(2*(n:ℝ)))) (inverseExponentialLaw s) := by
  have hW := seq_W hs hk
  have hlt : s/2 < 2*s := by linarith
  have hk' : Tendsto k atTop atTop := (snd_W (half_pos hs)).comp hW
  have hrv := (rv_tendsto (half_pos hs) hlt).comp hW
  have hp : ∀ p x, IsProbabilityMeasure (scaledVolumeLaw p x) := by
    intro p x
    have := h.1 p
    unfold scaledVolumeLaw
    infer_instance
  rw [← limit_law h hs]
  have hlim : WeakLimit (fun n => scaledVolumeLaw (k n) (v (k n)))
      (inverseExponentialLaw (π/sqrt 8)) :=
    ⟨fun n => h.2.2.2.1 (k n), h.2.2.2.2.1, fun φ => (h.2.2.2.2.2 φ).comp hk'⟩
  have hev : ∀ᶠ n in atTop, 0 < v (k n) := by
    filter_upwards [hk'.eventually (eventually_ge_atTop 2)] with n hn
    exact (P70.units_positive _ hn).2
  refine weakLimit_mul (r := fun n => 1/(2*(n:ℝ))/v (k n)) (fun n => hp _ _) h.2.1
    (fun n => have := hp (k n) (1/(2*(n:ℝ))); inferInstance) hlim ?_ ?_
  · have h1 := ((hk.pow 2).const_mul (8/π^2)).div hrv one_ne_zero
    have he : 8/π^2*s^2/1 = 8*s^2/π^2 := by ring
    rw [he] at h1
    apply h1.congr'
    filter_upwards [hev, hW.eventually (pos_W (half_pos hs))] with n hv ⟨hn, hB, _, _, hk0⟩
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [Pi.div_apply, Function.comp_apply, rv] at hB hk0 ⊢
    field_simp
    norm_num
  · filter_upwards [hev] with n hv
    exact scaled_law _ hv.ne'

lemma ratio_near {eps : ℝ} (heps : 0 < eps) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ ≤ eps ∧
    ∀ x y z : ℝ, |x-1| ≤ δ → |y-1| ≤ δ → |z-1| ≤ δ → |x/y/z^2-1| ≤ eps := by
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1/q.2.1/q.2.2^2) (1,1,1) := by
    refine ContinuousAt.div (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop) ?_ <;>
      norm_num
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc eps heps
  refine ⟨min (δ/2) (min (1/2) eps), by positivity, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun x y z hx hy hz => ?_⟩
  have hδ' : min (δ/2) (min (1/2) eps) < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := h (x := (x,y,z)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt (hx.trans_lt hδ') (max_lt (hy.trans_lt hδ') (hz.trans_lt hδ')))
  simp only [Real.dist_eq] at h1
  norm_num at h1
  exact h1.le

/-- U3.scaling, p.33. The units themselves are proved, so they are no hypothesis. -/
theorem U3_scaling_of (h1 : CriticalFK.S03.U3_criticalDisk) (h2 : CriticalFK.S03.E3_7)
    (h3 : CriticalFK.S03.E3_8) : CriticalFK.S03.U3_scaling := by
  refine ⟨fun a b eps ha hab heps => ?_, fun k s hs hk => weak_scaling h2 k hs hk⟩
  obtain ⟨δ, hδ, hδ2, hδe, hrat⟩ := ratio_near heps
  have ha' : 0 < a/2 := half_pos ha
  have hab' : a/2 < 2*b := by linarith
  have hball : ∀ c : ℝ, Metric.closedBall c δ ∈ 𝓝 c := fun c => Metric.closedBall_mem_nhds c hδ
  obtain ⟨N₁, H₁⟩ := eventually_W.1 (((pos_W (b := b) ha).and
    ((rv_tendsto ha hab).eventually (hball 1))).and
      ((mass_W h3 ha hab heps).and (central_W (b := b) ha hδ)))
  obtain ⟨N₂, H₂⟩ := eventually_W.1 ((pos_W (b := 2*b) ha').and
    (((rf_tendsto h1 ha' hab').eventually (hball 1)).and (mass_W h3 ha' hab' heps)))
  refine ⟨max 2 (max N₁ N₂), le_max_left _ _, fun n k l hn hw hc => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨⟨⟨hn2, hB, _, _, hk0⟩, hv⟩, hm, hcen⟩ := H₁ n k hn₁ hw
  have hl := hcen l hc
  simp only at hn2 hB hk0 hl hm
  have hs0 : 0 < (k:ℝ)/B n := div_pos hk0 hB
  have hlk := abs_le.1 (hl.trans hδ2)
  have hle : (l:ℝ)/B n = l/k*(k/B n) := by field_simp
  have hwk : scaleWindow (a/2) (2*b) n k :=
    ⟨by linarith [hw.1], by linarith [hw.2, ha.trans hab]⟩
  have hwl : scaleWindow (a/2) (2*b) n l := by
    unfold scaleWindow
    rw [hle]
    constructor
    · nlinarith [hw.1, hlk.1]
    · nlinarith [hw.2, hlk.2]
  obtain ⟨-, hfk, -⟩ := H₂ n k hn₂ hwk
  obtain ⟨⟨_, _, _, _, hl0⟩, hfl, hml⟩ := H₂ n l hn₂ hwl
  simp only at hl0
  rw [Real.dist_eq] at hv hfk hfl
  refine ⟨hv.trans hδe, hfk.trans hδe, ?_, hm, hml⟩
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hln := log_pos hn1
  have hf := (h1.1 k).2.2
  have h4 := hrat _ _ _ hfl hfk hl
  have he : rf (n,l)/rf (n,k)/((l:ℝ)/k)^2 = f l/f k := by
    simp only [rf]
    field_simp
  rwa [he] at h4

end CriticalFK.P82
