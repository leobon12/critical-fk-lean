import CriticalFK.P201HitOne

/-! P201: **along the nodes which keep one boundary ray, no fixed boundary interval survives**: the
probability that it belongs to one arc decays exponentially in the number of generations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 CriticalFK.P25.Tr

/-- All steps go to the side `σ`. -/
def PL (σ : Side) (κ : Nd) : Prop := ∀ i ∈ κ, i.1 = σ

/-- The nodes which are reached by steps to the side `σ` split with the weights `l`, `r`. -/
structure Pure (T : Tr) (σ : Side) (l r : ℝ) : Prop where
  law : ∀ κ, PL σ κ → (T.S κ).law = ln l r
  ok : ∀ κ, PL σ κ → ∀ i, (T.S κ).ok i = oks l r i
  kid : ∀ κ, PL σ κ → ∀ i, (T.S κ).kid i = kd l r i
  sep : ∀ᵐ c ∂ln l r, ∀ i j, i ≠ j → c ∈ oks l r i → c ∈ oks l r j → i.1 = j.1 →
    Disjoint (kd l r i c '' closure half) (kd l r j c '' closure half)

variable {T : Tr} {B : ℝ} {σ : Side} {l r : ℝ}

theorem PL.tail {i : Ix} {κ : Nd} (h : PL σ (i :: κ)) : i.1 = σ ∧ PL σ κ :=
  ⟨h i List.mem_cons_self, fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem Pure.kp (hP : Pure T σ l r) : ∀ {κ : Nd}, PL σ κ → Kp T σ κ
  | [], _, ω, _ => by
    show Lft (cj σ id)
    rw [cj_id]; exact Lft.id
  | i :: κ, h, ω, hω => by
    obtain ⟨h1, h2⟩ := h.tail
    have h3 : clf T σ (i :: κ) ω = clf T σ κ ω ∘ cj σ (kd l r i (ω κ)) := by
      unfold clf; rw [← hP.kid κ h2 i, ← cj_comp]; rfl
    rw [h3]
    exact (hP.kp h2 ω hω.1).comp (kd_side (by rw [← hP.ok κ h2]; exact hω.2) h1).1

theorem Pure.In_cons (hP : Pure T σ l r) {i : Ix} {κ : Nd} (h : PL σ (i :: κ)) {p q : ℝ} (hpq : p < q)
    {ω : Om} (hω : ω ∈ In T σ p q (i :: κ)) :
    ω κ ∈ oks l r i ∧ ω ∈ T.ex κ ∧ ∃ x y, x < y ∧ y < 0 ∧ rv (clf T σ κ ω) x = p ∧ rv (clf T σ κ ω) y = q ∧
      (∃ a : ℝ, a < 0 ∧ cj σ (kd l r i (ω κ)) (realPt a) = realPt x) ∧ ω κ ∈ Av σ x y := by
  obtain ⟨h1, h2⟩ := h.tail
  have hok : ω κ ∈ oks l r i := by rw [← hP.ok κ h2]; exact hω.1.2
  have hex : ω ∈ T.ex κ := hω.1.1
  have hL := hP.kp h2 ω hex
  obtain ⟨k1, k2⟩ := kd_side hok h1
  have h3 : clf T σ (i :: κ) ω = clf T σ κ ω ∘ cj σ (kd l r i (ω κ)) := by
    unfold clf; rw [← hP.kid κ h2 i, ← cj_comp]; rfl
  obtain ⟨-, a, b, ha, hb, e1, e2⟩ := hω
  set g := cj σ (kd l r i (ω κ)) with hg
  obtain ⟨a1, a2⟩ := k1.spec ha
  obtain ⟨b1, b2⟩ := k1.spec hb
  have c1 : rv (clf T σ κ ω) (rv g a) = p := by
    rw [← e1, h3]; unfold rv; rw [Function.comp_apply]
    congr 3; exact a1.symm
  have c2 : rv (clf T σ κ ω) (rv g b) = q := by
    rw [← e2, h3]; unfold rv; rw [Function.comp_apply]
    congr 3; exact b1.symm
  have hxy : rv g a < rv g b := by
    rcases lt_trichotomy (rv g a) (rv g b) with h4 | h4 | h4
    · exact h4
    · rw [h4, c2] at c1; exact absurd c1 hpq.ne'
    · have := (hL.lt h4 a2).1; rw [c1, c2] at this; exact absurd this (not_lt.2 hpq.le)
  have hab : a ≤ b := by
    by_contra hcon
    exact absurd (k1.lt (not_le.1 hcon) ha).1 (not_lt.2 hxy.le)
  refine ⟨hok, hex, rv g a, rv g b, hxy, b2, c1, c2, ⟨a, ha, a1⟩, disjoint_left.2 fun x hx hx2 => ?_⟩
  obtain ⟨t, ht, et⟩ := k1.surj hab hb (Ioo_subset_Icc_self (show -σ.sign * x ∈ Ioo _ _ from hx2))
  have ht0 : t < 0 := ht.2.trans_lt hb
  refine k2 _ (mem_rayL ht0) ?_
  rw [(k1.spec ht0).1, et, fl_real, ← mul_assoc, sg_sq, one_mul]
  exact hx

/-- The coordinate at a node is independent of the earlier generations. -/
theorem coord_mul (h : T.Ok B) (κ : Nd) {D : Set Om} (hD : MeasurableSet D)
    (hr : ∀ ω, rs κ.length ω ∈ D ↔ ω ∈ D) {A : Set Curve} (hA : MeasurableSet A) :
    T.P (D ∩ {ω | ω κ ∈ A}) = T.P D * (T.S κ).law A := by
  have := fun ν => (h ν).prob
  have e1 : rs κ.length ⁻¹' D = D := Set.ext hr
  have hE : MeasurableSet {ω : Om | ω [] ∈ A} := measurable_pi_apply ([] : Nd) hA
  have h1 := (indep_sb h κ).measure_inter_preimage_eq_mul _ _ hD hE
  rw [e1] at h1
  refine h1.trans ?_
  congr 1
  exact (measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) κ).measure_preimage hA.nullMeasurableSet

/-- **One generation.** -/
theorem Pure.step (hP : Pure T σ l r) (h : T.Ok B) {p q : ℝ} (hpq : p < q)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc : 1 < c ^ 2 * (p / q)) {κ : Nd} (hκ : PL σ κ) :
    T.P (⋃ i : {i : Ix // i.1 = σ}, In T σ p q (i.1 :: κ)) ≤
      ln l r (Av σ (-(c ^ 2 * (p / q))) (-1)) * T.P (In T σ p q κ) := by
  set t := c ^ 2 * (p / q) with ht
  have hK := hP.kp hκ
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let G : ℕ → Set Om := fun n => {ω | ω ∈ In T σ p q κ ∧ ((e n).1 : ℝ) < (e n).2 ∧ ((e n).2 : ℝ) < 0 ∧
    t ≤ ((e n).1 : ℝ) / (e n).2 ∧ p < rv (clf T σ κ ω) (e n).1 ∧ rv (clf T σ κ ω) (e n).2 < q}
  let D : ℕ → Set Om := fun n => {ω | ω ∈ G n ∧ ∀ m < n, ω ∉ G m}
  have hGm : ∀ n, MeasurableSet (G n) := fun n => by
    by_cases h1 : ((e n).1 : ℝ) < (e n).2 ∧ ((e n).2 : ℝ) < 0
    · refine (meas_In h hpq hK).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (?_ : MeasurableSet ({ω | p < rv (clf T σ κ ω) (e n).1} ∩
          {ω | rv (clf T σ κ ω) (e n).2 < q})))))
      exact (measurableSet_lt measurable_const (meas_rv h σ κ (h1.1.trans h1.2))).inter
        (measurableSet_lt (meas_rv h σ κ h1.2) measurable_const)
    · have : G n = ∅ := eq_empty_of_forall_notMem fun ω hω => h1 ⟨hω.2.1, hω.2.2.1⟩
      rw [this]; exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := fun n => by
    have : D n = G n ∩ ⋂ (m : ℕ) (_ : m < n), (G m)ᶜ := by
      ext ω; simp only [D, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    rw [this]
    exact (hGm n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hGm m).compl)
  have hGr : ∀ n ω, rs κ.length ω ∈ G n ↔ ω ∈ G n := fun n ω => by
    simp only [G, mem_ofPred_eq, cl_rs, In_rs]
  have hDr : ∀ n ω, rs κ.length ω ∈ D n ↔ ω ∈ D n := fun n ω => by
    simp only [D, mem_ofPred_eq, hGr]
  have hDd : Pairwise (Function.onFun Disjoint D) := by
    intro m n hmn
    refine disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hmn with h3 | h3
    · exact h2.2 m h3 h1.1
    · exact h1.2 n h3 h2.1
  have hDsub : ⋃ n, D n ⊆ In T σ p q κ := iUnion_subset fun n ω hω => hω.1.1
  have hcov : ∀ ω ∈ In T σ p q κ, ∃ n, ω ∈ D n := by
    intro ω hω
    have hL := hK ω hω.1
    suffices hG : ∃ n, ω ∈ G n by
      exact ⟨Nat.find hG, Nat.find_spec hG, fun m hm => Nat.find_min hG hm⟩
    obtain ⟨-, x, y, hx, hy, ex, ey⟩ := id hω
    have hxy : x < y := by
      rcases lt_trichotomy x y with h1 | h1 | h1
      · exact h1
      · rw [h1, ey] at ex; exact absurd ex hpq.ne'
      · have := (hL.lt h1 hx).1; rw [ex, ey] at this; exact absurd this (not_lt.2 hpq.le)
    have hrat : p / q ≤ x / y := by have := (hL.lt hxy hy).2; rwa [ex, ey] at this
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x < c * x by nlinarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y / c < y by rw [div_lt_iff₀ hc0]; nlinarith)
    have hb0 : (b : ℝ) < 0 := hb2.trans hy
    have hty : t * y ≥ c ^ 2 * x := by
      have h1 : t ≤ c ^ 2 * (x / y) := by rw [ht]; gcongr
      have h2 : c ^ 2 * (x / y) * y = c ^ 2 * x := by rw [mul_assoc, div_mul_cancel₀ _ hy.ne]
      nlinarith
    have hab : (a : ℝ) ≤ t * b := by
      have h2 : y < b * c := by rwa [div_lt_iff₀ hc0] at hb1
      have h3 : c * (c * x) ≤ c * (t * b) := by nlinarith
      exact ha2.le.trans (le_of_mul_le_mul_left h3 hc0)
    obtain ⟨n, hn⟩ := he (a, b)
    refine ⟨n, hω, ?_⟩
    rw [hn]
    refine ⟨by show (a : ℝ) < b; nlinarith, hb0, by rwa [le_div_iff_of_neg hb0], ?_, ?_⟩
    · have := (hL.lt ha1 (show (a : ℝ) < 0 by nlinarith)).1
      rwa [ex] at this
    · have := (hL.lt hb2 hy).1
      rwa [ey] at this
  have hsub : (⋃ i : {i : Ix // i.1 = σ}, In T σ p q (i.1 :: κ)) ⊆
      ⋃ n, D n ∩ {ω | ω κ ∈ Av σ (e n).1 (e n).2} := by
    refine iUnion_subset fun i ω hω => ?_
    have hi : PL σ (i.1 :: κ) := fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact i.2
      · exact hκ j hj
    obtain ⟨-, hex, x, y, hxy, hy, ex, ey, -, hav⟩ := hP.In_cons hi hpq hω
    obtain ⟨n, hn⟩ := hcov ω ⟨hex, x, y, hxy.trans hy, hy, ex, ey⟩
    have hL := hK ω hex
    obtain ⟨-, g1, g2, -, g4, g5⟩ := hn.1
    refine mem_iUnion.2 ⟨n, hn, Disjoint.mono_right (fun z hz => ?_) hav⟩
    have hz : -σ.sign * z ∈ Ioo ((e n).1 : ℝ) (e n).2 := hz
    have k1 : x < (e n).1 := by
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
      · have := (hL.lt h1 (hxy.trans hy)).1; rw [ex] at this; linarith
      · rw [h1, ex] at g4; exact lt_irrefl _ g4
    have k2 : ((e n).2 : ℝ) < y := by
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
      · have := (hL.lt h1 g2).1; rw [ey] at this; linarith
      · rw [← h1, ey] at g5; exact lt_irrefl _ g5
    exact ⟨k1.trans hz.1, hz.2.trans k2⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑' n, T.P (D n ∩ {ω | ω κ ∈ Av σ (e n).1 (e n).2}) := measure_iUnion_le _
    _ ≤ ∑' n, ln l r (Av σ (-t) (-1)) * T.P (D n) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [coord_mul h κ (hDm n) (hDr n) (meas_Av _ _ _), hP.law κ hκ, mul_comm]
      by_cases hne : (D n).Nonempty
      · obtain ⟨ω, hω⟩ := hne
        exact mul_le_mul' (Av_le hω.1.2.2.1 hω.1.2.2.2.1) le_rfl
      · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty, mul_zero, mul_zero]
    _ = ln l r (Av σ (-t) (-1)) * T.P (⋃ n, D n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hDd hDm]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono hDsub)

/-- The children of a node have different points of a ray. -/
theorem Pure.sum (hP : Pure T σ l r) (h : T.Ok B) {p q : ℝ} (hpq : p < q) {κ : Nd} (hκ : PL σ κ) :
    ∑' i : {i : Ix // i.1 = σ}, T.P (In T σ p q (i.1 :: κ)) =
      T.P (⋃ i : {i : Ix // i.1 = σ}, In T σ p q (i.1 :: κ)) := by
  have := fun ν => (h ν).prob
  have hi : ∀ i : {i : Ix // i.1 = σ}, PL σ (i.1 :: κ) := fun i j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact i.2
    · exact hκ j hj
  refine (measure_iUnion₀ (fun i j hij => ?_) fun i => (meas_In h hpq (hP.kp (hi i))).nullMeasurableSet).symm
  have hs := hP.sep
  rw [← hP.law κ hκ] at hs
  have hs' : ∀ᵐ ω ∂T.P, ∀ i j, i ≠ j → ω κ ∈ oks l r i → ω κ ∈ oks l r j → i.1 = j.1 →
      Disjoint (kd l r i (ω κ) '' closure half) (kd l r j (ω κ) '' closure half) :=
    (measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) κ).quasiMeasurePreserving.ae hs
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hs')
  intro hall
  obtain ⟨k1, hex, x, y, hxy, hy, ex, -, ⟨a, ha, ea⟩, -⟩ := hP.In_cons (hi i) hpq hω.1
  obtain ⟨k2, -, x', y', hxy', hy', ex', -, ⟨a', ha', ea'⟩, -⟩ := hP.In_cons (hi j) hpq hω.2
  have hL := hP.kp hκ ω hex
  have hxx : x = x' := by
    rcases lt_trichotomy x x' with h1 | h1 | h1
    · have := (hL.lt h1 (hxy'.trans hy')).1; rw [ex, ex'] at this; exact absurd this (lt_irrefl _)
    · exact h1
    · have := (hL.lt h1 (hxy.trans hy)).1; rw [ex, ex'] at this; exact absurd this (lt_irrefl _)
  have key : ∀ (i : Ix) (a : ℝ), a < 0 → fl σ (cj σ (kd l r i (ω κ)) (realPt a)) ∈ kd l r i (ω κ) '' closure half :=
    fun i a ha => ⟨fl σ (realPt a), fl_closed σ (N5_3Fin.shore_subset (mem_shoreL ha.le)), (fl_fl σ _).symm⟩
  refine disjoint_left.1 (hall i.1 j.1 (fun e => hij (Subtype.ext e)) k1 k2 (i.2.trans j.2.symm))
    (key i.1 a ha) ?_
  rw [ea, hxx, ← ea']
  exact key j.1 a' ha'

/-- **All generations.** -/
theorem Pure.decay (hP : Pure T σ l r) (h : T.Ok B) {p q : ℝ} (hpq : p < q)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc : 1 < c ^ 2 * (p / q)) (n : ℕ) : ∀ {κ : Nd}, PL σ κ →
    T.P {ω | ∃ ι : Nd, ι.length = n ∧ PL σ ι ∧ ω ∈ In T σ p q (ι ++ κ)} ≤
      ln l r (Av σ (-(c ^ 2 * (p / q))) (-1)) ^ n * T.P (In T σ p q κ) := by
  induction n with
  | zero =>
    intro κ _
    rw [pow_zero, one_mul]
    refine measure_mono ?_
    rintro ω ⟨ι, h1, -, h2⟩
    rw [List.length_eq_zero_iff.1 h1] at h2
    exact h2
  | succ n ih =>
    intro κ hκ
    have hsub : {ω | ∃ ι : Nd, ι.length = n + 1 ∧ PL σ ι ∧ ω ∈ In T σ p q (ι ++ κ)} ⊆
        ⋃ i : {i : Ix // i.1 = σ}, {ω | ∃ ι : Nd, ι.length = n ∧ PL σ ι ∧ ω ∈ In T σ p q (ι ++ i.1 :: κ)} := by
      rintro ω ⟨ι, h1, h2, h3⟩
      rcases List.eq_nil_or_concat ι with rfl | ⟨ι, i, rfl⟩
      · simp at h1
      rw [List.concat_eq_append] at h1 h2 h3
      refine mem_iUnion.2 ⟨⟨i, h2 i (by simp)⟩, ι, by simpa using h1, fun j hj => h2 j (by simp [hj]), ?_⟩
      simpa using h3
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    calc _ ≤ ∑' i : {i : Ix // i.1 = σ}, ln l r (Av σ (-(c ^ 2 * (p / q))) (-1)) ^ n * T.P (In T σ p q (i.1 :: κ)) :=
          ENNReal.tsum_le_tsum fun i => ih fun j hj => by
            rcases List.mem_cons.1 hj with rfl | hj
            · exact i.2
            · exact hκ j hj
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, hP.sum h hpq hκ, pow_succ (ln l r (Av σ (-(c ^ 2 * (p / q))) (-1))) n, mul_assoc]
        exact mul_le_mul' le_rfl (hP.step h hpq hc0 hc1 hc hκ)

/-- **No fixed interval survives.** -/
theorem Pure.hit (hP : Pure T σ l r) (h : T.Ok B) (hl : -2 < l) (hr : -2 < r) (hσ : σ.select l r < avoid 4)
    {p q : ℝ} (hpq : p < q) (hq : q < 0) :
    ∀ᵐ ω ∂T.P, ∃ n, ∀ ι : Nd, ι.length = n → PL σ ι → ω ∉ In T σ p q ι := by
  have hp := h.prob
  have hu : 1 < p / q := by rw [lt_div_iff_of_neg hq]; linarith
  set u := p / q with hud
  set c := (1 + u⁻¹) / 2 with hcd
  have hu0 : 0 < u := by linarith
  have hui : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
  have hui0 : 0 < u⁻¹ := by positivity
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hcd]; linarith
  have hc : 1 < c ^ 2 * u := by
    have : c ^ 2 * u - 1 = (u - 1) ^ 2 / (4 * u) := by rw [hcd]; field_simp; ring
    have h1 : 0 < (u - 1) ^ 2 / (4 * u) := by
      have : 0 < u - 1 := by linarith
      positivity
    linarith
  have hθ := Av_lt hl hr hσ hc
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) zero_le
  refine le_trans (measure_mono fun ω hω => ?_) ((hP.decay h hpq hc0 hc1 hc n (κ := []) (fun _ hj => by simp at hj)).trans ?_)
  · have hω : ¬ ∃ n, ∀ ι : Nd, ι.length = n → PL σ ι → ω ∉ In T σ p q ι := hω
    push Not at hω
    obtain ⟨ι, h1, h2, h3⟩ := hω n
    exact ⟨ι, h1, h2, by simpa using h3⟩
  · exact mul_le_of_le_one_right zero_le prob_le_one

end CriticalFK.P201
