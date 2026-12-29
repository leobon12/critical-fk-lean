import CriticalFK.P442Restart

/-! The gluing identity: a raw path up to `T`, then a path conditioned to end at the remaining
displacement, has the density of the bridge at every time before the end. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
namespace CriticalFK.P442
open F04

lemma measurable_rho_comp {A : Type*} [MeasurableSpace A] {s : ℝ} (hs : 0 < s) {g : A → ℝ × ℝ}
    (hg : Measurable g) : Measurable (fun a => rho s (g a)) := (measurable_rho hs).comp hg

lemma key_one {T s : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ)
    {G : X × (Iic s → ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ a, rho T (z - a.val T) * (∫⁻ d, G (a, past s d) ∂ker T (z - a.val T)) ∂PL =
      ∫⁻ x, rho T x * (∫⁻ d, rho T (z - x) *
          (∫⁻ a, G (a, past s d) ∂ker T (z - x)) ∂ker T x) := by
  have hT' : (0 : ℝ) < T := hT
  have hGd : Measurable (fun p : X × X => G (p.1, past s p.2)) :=
    hG.comp (measurable_fst.prodMk ((measurable_past s).comp measurable_snd))
  have hΦ1 : Measurable (fun p : (ℝ × ℝ) × X =>
      rho T (z - p.1) * ∫⁻ d, G (p.2, past s d) ∂ker T (z - p.1)) :=
    (measurable_rho_comp hT' (measurable_const.sub measurable_fst)).mul
      (measurable_ker T (g := fun p : (ℝ × ℝ) × X => z - p.1) (measurable_const.sub measurable_fst)
        (F := fun q => G (q.1.2, past s q.2))
        (hGd.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  refine (disintegrate hT hΦ1).trans ?_
  rw [← lintegral_sub_left_eq_self _ z]
  refine lintegral_congr fun x => ?_
  have h1 : Measurable (fun a : X => ∫⁻ d, G (a, past s d) ∂ker T x) := hGd.lintegral_prod_right'
  have h2 : Measurable (fun d : X => ∫⁻ a, G (a, past s d) ∂ker T (z - x)) :=
    hGd.lintegral_prod_left'
  have h3 : ∫⁻ a, (∫⁻ d, G (a, past s d) ∂ker T x) ∂ker T (z - x) =
      ∫⁻ d, (∫⁻ a, G (a, past s d) ∂ker T (z - x)) ∂ker T x :=
    lintegral_lintegral_swap hGd.aemeasurable
  dsimp only
  rw [sub_sub_cancel, lintegral_const_mul _ h1, lintegral_const_mul _ h2, h3, mul_left_comm]

lemma key_mid {T s b : ℝ≥0} (hT : 0 < T) (hb : 0 < b) (hTs : T = s + b)
    {J : (Iic s → ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hJ : Measurable J) :
    ∫⁻ x, rho T x * (∫⁻ d, J (past s d, x) ∂ker T x) =
      ∫⁻ d, (∫⁻ x, rho b (x - d.val s) * J (past s d, x)) ∂PL := by
  have h2 := markov s hb hJ
  rw [← hTs] at h2
  rw [← h2]
  exact (disintegrate hT (Φ := fun p => J (past s p.2, p.1))
    (hJ.comp (((measurable_past s).comp measurable_snd).prodMk measurable_fst))).symm

lemma measurable_mid {T s : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ)
    {G : X × (Iic s → ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : (Iic s → ℝ × ℝ) × (ℝ × ℝ) =>
      rho T (z - p.2) * ∫⁻ a, G (a, p.1) ∂ker T (z - p.2)) := by
  have hF : Measurable (fun q : ((Iic s → ℝ × ℝ) × (ℝ × ℝ)) × X => G (q.2, q.1.1)) :=
    hG.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hg : Measurable (fun p : (Iic s → ℝ × ℝ) × (ℝ × ℝ) => z - p.2) :=
    measurable_const.sub measurable_snd
  exact (measurable_rho_comp (NNReal.coe_pos.2 hT) hg).mul (measurable_ker T hg hF)

lemma key_three {T b : ℝ≥0} (hT : 0 < T) (hb : 0 < b) (z y : ℝ × ℝ) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, rho b (x - y) * (rho T (z - x) * ∫⁻ a, g a ∂ker T (z - x)) =
      ∫⁻ a, rho b (z - a.val T - y) * g a ∂PL := by
  have hb' : (0 : ℝ) < b := hb
  have hΦ3 : Measurable (fun p : (ℝ × ℝ) × X => rho b (z - p.1 - y) * g p.2) :=
    (measurable_rho_comp hb' ((measurable_const.sub measurable_fst).sub measurable_const)).mul
      (hg.comp measurable_snd)
  refine Eq.trans ?_ (disintegrate hT hΦ3).symm
  rw [← lintegral_sub_left_eq_self _ z]
  refine lintegral_congr fun x => ?_
  dsimp only
  rw [sub_sub_cancel, lintegral_const_mul _ hg, mul_left_comm]

theorem glue_identity {T s b : ℝ≥0} (hb : 0 < b) (hTs : T = s + b) (z : ℝ × ℝ)
    {G : X × (Iic s → ℝ × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ a, rho T (z - a.val T) * (∫⁻ d, G (a, past s d) ∂ker T (z - a.val T)) ∂PL =
      ∫⁻ a, (∫⁻ d, rho b (z - a.val T - d.val s) * G (a, past s d) ∂PL) ∂PL := by
  have hT : 0 < T := by rw [hTs]; positivity
  have hb' : (0 : ℝ) < b := hb
  have hGd : Measurable (fun p : X × X => G (p.1, past s p.2)) :=
    hG.comp (measurable_fst.prodMk ((measurable_past s).comp measurable_snd))
  have hm : Measurable (fun p : X × X =>
      rho b (z - p.2.val T - p.1.val s) * G (p.2, past s p.1)) :=
    (measurable_rho_comp hb' ((measurable_const.sub
      ((measurable_val T).comp measurable_snd)).sub ((measurable_val s).comp measurable_fst))).mul
      (hGd.comp measurable_swap)
  refine (key_one hT z hG).trans ((key_mid hT hb hTs (measurable_mid hT z hG)).trans ?_)
  refine Eq.trans (lintegral_congr fun d => ?_) (lintegral_lintegral_swap hm.aemeasurable)
  exact key_three hT hb z (d.val s) (hG.comp measurable_prodMk_right)

/-- Chapman–Kolmogorov with a displaced start. -/
lemma chapman_shift {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) (y z : ℝ × ℝ) :
    ∫⁻ x, rho b (x - y) * rho c (z - x) = rho (b + c) (z - y) := by
  have hc' : (0 : ℝ) < c := hc
  rw [← chapman b hc (z - y), marginal hb (F := fun x => rho c (z - y - x))
    (measurable_rho_comp hc' (measurable_const.sub measurable_id))]
  rw [← lintegral_add_left_eq_self _ y]
  refine lintegral_congr fun x => ?_
  rw [add_sub_cancel_left, sub_sub]

/-- The bridge densities are consistent. -/
lemma density_consistent {t s r : ℝ≥0} (hrs : r ≤ s) (hs : s < t) (z : ℝ × ℝ)
    {F : (Iic r → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, rho (t - s) (z - w.val s) * F (past r w) ∂PL =
      ∫⁻ w, rho (t - r) (z - w.val r) * F (past r w) ∂PL := by
  rcases hrs.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ≥0, 0 < b ∧ s = r + b :=
    ⟨s - r, tsub_pos_of_lt hlt, (add_tsub_cancel_of_le hlt.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ≥0, 0 < c ∧ t = r + b + c :=
    ⟨t - (r + b), tsub_pos_of_lt hs, (add_tsub_cancel_of_le hs.le).symm⟩
  have hc' : (0 : ℝ) < c := hc
  have hb' : (0 : ℝ) < b := hb
  have e1 : ((r + b + c : ℝ≥0) : ℝ) - ((r + b : ℝ≥0) : ℝ) = c := by push_cast; ring
  have e2 : ((r + b + c : ℝ≥0) : ℝ) - (r : ℝ) = b + c := by push_cast; ring
  rw [e1, e2]
  have hH : Measurable (fun p : (Iic r → ℝ × ℝ) × (ℝ × ℝ) => rho c (z - p.2) * F p.1) :=
    (measurable_rho_comp hc' (measurable_const.sub measurable_snd)).mul (hF.comp measurable_fst)
  refine (markov r hb hH).trans (lintegral_congr fun w => ?_)
  have hm : Measurable (fun x : ℝ × ℝ => rho b (x - w.val r) * rho c (z - x)) :=
    (measurable_rho_comp hb' (measurable_id.sub measurable_const)).mul
      (measurable_rho_comp hc' (measurable_const.sub measurable_id))
  rw [← chapman_shift hb hc, ← lintegral_mul_const _ hm]
  exact lintegral_congr fun x => (mul_assoc _ _ _).symm

end CriticalFK.P442
