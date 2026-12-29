import CriticalFK.P125Strip
import CriticalFK.P125Costs
import CriticalFK.P125Box
import LQGMetric.Metric.Internal

/-! P125. Costs in the image of the fixed box against costs of the metric in the chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.MetricGeometry IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- The piece of a path between two times, with time `[0,1]`. -/
def sub (p : C(ℝ, ℂ)) (a b : ℝ) : C(ℝ, ℂ) := ⟨fun t => p (a + (b - a) * t), by fun_prop⟩

lemma sub_mem {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ht
  have := mul_nonneg (sub_nonneg.2 hab) h1
  have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)
  constructor <;> linarith

lemma length_sub (D : ℂ → ℂ → ℝ≥0∞) (P : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    S06.length D P a b ≤ S06.length D (fun t => P (a + (b - a) * t)) 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have use : ∀ t' : ℕ → ℝ, Monotone t' → t' 0 = 0 → t' n = 1 → (∀ i ≤ n, a + (b - a) * t' i = t i) →
      ∑ i ∈ Finset.range n, D (P (t i)) (P (t (i + 1))) ≤ S06.length D (fun t => P (a + (b - a) * t)) 0 1 := by
    intro t' h1 h2 h3 h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      (le_iSup_of_le n (le_iSup_of_le t' (le_iSup_of_le h1 (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl)))))
    rw [Finset.mem_range] at hi
    show _ = D (P (a + (b - a) * t' i)) (P (a + (b - a) * t' (i + 1)))
    rw [h4 i hi.le, h4 (i + 1) hi]
  rcases hab.lt_or_eq with h | h
  · have hd : 0 < b - a := sub_pos.2 h
    refine use (fun i => (t i - a) / (b - a)) (fun i j hij => ?_) ?_ ?_ fun i _ => ?_
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (ht hij) _) hd.le
    · show (t 0 - a) / (b - a) = 0
      rw [h0, sub_self, zero_div]
    · show (t n - a) / (b - a) = 1
      rw [hn, div_self hd.ne']
    · show a + (b - a) * ((t i - a) / (b - a)) = t i
      field_simp; ring
  · rcases Nat.eq_zero_or_pos n with h' | h'
    · subst h'; simp
    · refine use (fun i => if i = 0 then 0 else 1) (fun i j hij => ?_) (if_pos rfl) (if_neg h'.ne') fun i hi => ?_
      · show (if i = 0 then (0 : ℝ) else 1) ≤ if j = 0 then 0 else 1
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact zero_le_one
        · omega
        · exact le_rfl
      · have h1 := ht (Nat.zero_le i)
        have h2 := ht hi
        rw [h0] at h1; rw [hn] at h2
        rw [← h, sub_self, zero_mul, add_zero]
        linarith

lemma length_sub' (D : ℂ → ℂ → ℝ≥0∞) (P : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    S06.length D (fun t => P (a + (b - a) * t)) 0 1 ≤ S06.length D P a b := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_iSup_of_le n (le_iSup_of_le (fun i => a + (b - a) * t i) (le_iSup_of_le (fun i j hij => ?_)
    (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))))
  · have := mul_le_mul_of_nonneg_left (ht hij) (sub_nonneg.2 hab)
    show a + (b - a) * t i ≤ a + (b - a) * t j
    linarith
  · show a + (b - a) * t 0 = a
    rw [h0]; ring
  · show a + (b - a) * t n = b
    rw [hn]; ring

lemma len_sub (d : ContMetric) (p : C(ℝ, ℂ)) {a b : ℝ} (hab : a ≤ b) : d.len (sub p a b) 0 1 ≤ d.len p a b := by
  rw [← length_ext, ← length_ext]; exact length_sub' _ _ hab

lemma len_sum (d : ContMetric) (p : ℝ → ℂ) {t : ℕ → ℝ} (ht : Monotone t) {n : ℕ} (h0 : t 0 = 0) (hn : t n = 1) :
    ∑ i ∈ Finset.range n, d.len p (t i) (t (i + 1)) = d.len p 0 1 := by
  have := sum_curveLength_eq (d.pt ∘ p) ht n
  rw [h0, hn] at this; exact this

lemma aff_cont (ρ : ℝ) (x : ℂ) : Continuous (aff ρ x) := by unfold aff; fun_prop

/-- A path pushed to the image. -/
def push (ρ : ℝ) (x : ℂ) {V : Set ℂ} (p : S06.InteriorPath V) : S06.InteriorPath (aff ρ x '' V) :=
  ⟨⟨fun t => aff ρ x (p.1 t), (aff_cont ρ x).comp p.1.continuous⟩, fun t ht => ⟨_, p.2 t ht, rfl⟩⟩

/-- Lengths of paths in the image of the box are `κ` times lengths for `d`. -/
def Ch (D : ℂ → ℂ → ℝ≥0∞) (d : ContMetric) (ρ : ℝ) (x : ℂ) (κ : ℝ≥0∞) : Prop :=
  ∀ p : S06.InteriorPath (points Vw), S06.length D (fun t => aff ρ x (p.1 t)) 0 1 = κ * d.len p.1 0 1

/-- The same as an upper bound. -/
def Dm (D : ℂ → ℂ → ℝ≥0∞) (d : ContMetric) (ρ : ℝ) (x : ℂ) (κ : ℝ≥0∞) : Prop :=
  ∀ p : S06.InteriorPath (points Vw), S06.length D (fun t => aff ρ x (p.1 t)) 0 1 ≤ κ * d.len p.1 0 1

section
variable {D : ℂ → ℂ → ℝ≥0∞} {d : ContMetric} {ρ : ℝ} {x : ℂ} {κ : ℝ≥0∞}

lemma ch_sub (h : Ch D d ρ x κ) (p : S06.InteriorPath (points Vw)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    S06.length D (fun t => aff ρ x (p.1 t)) a b ≤ κ * d.len p.1 a b :=
  (length_sub D _ hab).trans ((h ⟨sub p.1 a b, fun _ ht => p.2 _ (sub_mem ha hab hb ht)⟩).le.trans
    (mul_le_mul' le_rfl (len_sub d p.1 hab)))

variable {w : ℂ → ℝ≥0∞} {W : ℝ≥0∞}

lemma wl_le (h : Ch D d ρ x κ) (hw : ∀ u ∈ points Vw, w (aff ρ x u) ≤ W) (p : S06.InteriorPath (points Vw)) :
    S06.weightedLength D w (fun t => aff ρ x (p.1 t)) ≤ W * κ * d.len p.1 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  rw [← len_sum d p.1 ht h0 hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : 0 ≤ t i := h0 ▸ ht (Nat.zero_le _)
  have h2 : t (i + 1) ≤ 1 := hn ▸ ht hi
  have h3 : t i ≤ t (i + 1) := ht (Nat.le_succ i)
  rw [mul_assoc]
  exact mul_le_mul' ((iInf₂_le (t i) ⟨le_rfl, h3⟩).trans (hw _ (p.2 _ ⟨h1, h3.trans h2⟩))) (ch_sub h p h1 h3 h2)

/-- The weighted distance is dominated in the box. -/
theorem dm_weighted (h : Ch D d ρ x κ) (hw : ∀ u ∈ points Vw, w (aff ρ x u) ≤ W) {U : Set ℂ}
    (hU : aff ρ x '' points Vw ⊆ U) : Dm (S06.weightedDistance U D w) d ρ x (W * κ) := fun p => by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  rw [← len_sum d p.1 ht h0 hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h1 : 0 ≤ t i := h0 ▸ ht (Nat.zero_le _)
  have h2 : t (i + 1) ≤ 1 := hn ▸ ht hi
  have h3 : t i ≤ t (i + 1) := ht (Nat.le_succ i)
  let q : S06.InteriorPath (points Vw) := ⟨sub p.1 (t i) (t (i + 1)), fun _ hs => p.2 _ (sub_mem h1 h3 h2 hs)⟩
  let q' : S06.InteriorPath U := ⟨(push ρ x q).1, fun s hs => hU ((push ρ x q).2 s hs)⟩
  refine le_trans (iInf_le_of_le q' (iInf_le_of_le ?_ (iInf_le _ ?_))) ((wl_le h hw q).trans
    (mul_le_mul' le_rfl (len_sub d p.1 h3)))
  · show aff ρ x (p.1 (t i + (t (i + 1) - t i) * 0)) = _
    rw [mul_zero, add_zero]
  · show aff ρ x (p.1 (t i + (t (i + 1) - t i) * 1)) = _
    rw [mul_one, add_sub_cancel]

theorem set_le (h : Dm D d ρ x κ) (h0 : κ ≠ 0) (hκ : κ ≠ ⊤) {U A B U' A' B' : Set ℂ} (hU : U ⊆ points Vw)
    (hU' : aff ρ x '' U ⊆ U') (hA' : aff ρ x '' A ⊆ A') (hB' : aff ρ x '' B ⊆ B') :
    S06.setCost D U' A' B' ≤ κ * S06.setCost (ext d) U A B := by
  unfold S06.setCost
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun p => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun h1 => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun h2 => ?_
  rw [length_ext]
  exact iInf_le_of_le ⟨(push ρ x p).1, fun t ht => hU' ((push ρ x p).2 t ht)⟩ (iInf_le_of_le (hA' ⟨_, h1, rfl⟩)
    (iInf_le_of_le (hB' ⟨_, h2, rfl⟩) (h ⟨p.1, fun t ht => hU (p.2 t ht)⟩)))

/-- The inverse chart. -/
lemma aff_inv (hρ : 0 < ρ) (z : ℂ) : aff ρ x ((z - x) / ρ) = z := by
  have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  simp only [aff]; field_simp; ring

lemma aff_inj (hρ : 0 < ρ) {u v : ℂ} (h : aff ρ x u = aff ρ x v) : u = v := by
  have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  exact mul_left_cancel₀ this (add_right_cancel h)

theorem set_ge (h : Ch D d ρ x κ) (hρ : 0 < ρ) {U A B : Set ℂ} (hU : U ⊆ points Vw) :
    κ * S06.setCost (ext d) U A B ≤ S06.setCost D (aff ρ x '' U) (aff ρ x '' A) (aff ρ x '' B) := by
  unfold S06.setCost
  refine le_iInf fun P => le_iInf fun h1 => le_iInf fun h2 => ?_
  have back : ∀ {S : Set ℂ} {z : ℂ}, z ∈ aff ρ x '' S → (z - x) / ρ ∈ S := fun {S z} hz => by
    obtain ⟨u, hu, rfl⟩ := hz
    have : (aff ρ x u - x) / ρ = u := aff_inj hρ (aff_inv hρ _)
    rwa [this]
  let p : S06.InteriorPath U := ⟨⟨fun t => (P.1 t - x) / ρ, by fun_prop⟩, fun t ht => back (P.2 t ht)⟩
  have e : (fun t => aff ρ x (p.1 t)) = P.1 := funext fun t => aff_inv hρ _
  have := h ⟨p.1, fun t ht => hU (p.2 t ht)⟩
  rw [e, ← length_ext] at this
  rw [this]
  exact mul_le_mul' le_rfl (iInf_le_of_le p (iInf_le_of_le (back h1) (iInf_le _ (back h2))))

theorem wind_le (h : Dm D d ρ x κ) (h0 : κ ≠ 0) (hκ : κ ≠ ⊤) (hρ : 0 < ρ) {c : ℂ} {r : ℝ}
    (hU : {u | r < dist u c ∧ dist u c < 2 * r} ⊆ points Vw) :
    S06.windingCost D (aff ρ x c) (ρ * r) ≤ κ * S06.windingCost (ext d) c r := by
  have hd : ∀ u v, dist (aff ρ x u) (aff ρ x v) = ρ * dist u v := fun u v => by
    rw [dist_eq_norm, dist_eq_norm, show aff ρ x u - aff ρ x v = (ρ : ℂ) * (u - v) by simp only [aff]; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  unfold S06.windingCost
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun p => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun h1 => ?_
  rw [ENNReal.mul_iInf_of_ne h0 hκ]
  refine le_iInf fun h2 => ?_
  rw [length_ext]
  let P : S06.InteriorPath {w | ρ * r < dist w (aff ρ x c) ∧ dist w (aff ρ x c) < 2 * (ρ * r)} :=
    ⟨(push ρ x p).1, fun t ht => by
      obtain ⟨a, b⟩ := p.2 t ht
      show ρ * r < dist (aff ρ x (p.1 t)) _ ∧ dist (aff ρ x (p.1 t)) _ < _
      rw [hd]
      constructor <;> nlinarith⟩
  have e1 : P.1 0 = P.1 1 := congrArg (aff ρ x) h1
  have e2 : S06.Separates P.1 (aff ρ x c) (3 * (ρ * r)) := fun q hq hq' => by
    obtain ⟨t, ht, s, hs, e⟩ := h2 ⟨fun t => (q t - x) / ρ, by fun_prop⟩
      (aff_inj hρ ((aff_inv hρ _).trans hq)) (by
        have := hd ((q 1 - x) / ρ) c
        rw [aff_inv hρ] at this
        rw [this] at hq'
        show 3 * r < dist ((q 1 - x) / ρ) c
        nlinarith)
    refine ⟨t, ht, s, hs, ?_⟩
    show aff ρ x (p.1 s) = q t
    rw [e]; exact aff_inv hρ _
  exact iInf_le_of_le P (iInf_le_of_le e1 (iInf_le_of_le e2 (h ⟨p.1, fun t ht => hU (p.2 t ht)⟩)))

end

/-- The affine image of a good crossing problem. -/
theorem Good.map {U A B : Set ℂ} (h : Good U A B) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Good (aff r z '' U) (aff r z '' A) (aff r z '' B) := by
  have hc := aff_cont r z
  have hi : Function.Injective (aff r z) := fun _ _ => aff_inj hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  exact ⟨((Homeomorph.mulLeft₀ (r : ℂ) hr').trans (Homeomorph.addRight z)).isOpenMap _ h.oU,
    h.cU.image _ hc.continuousOn, h.kA.image hc, h.kB.image hc, h.cA.image _ hc.continuousOn, h.cB.image _ hc.continuousOn,
    image_mono h.sA, image_mono h.sB, (disjoint_image_iff hi).2 h.dj,
    fun hs => h.nA (subsingleton_of_image hi _ hs), fun hs => h.nB (subsingleton_of_image hi _ hs)⟩

end CriticalFK.P125
