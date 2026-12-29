import CriticalFK.P1924Form

/-! P1924: `H22.Gap6`, the limit of the key part. All limits are taken along one filter on (index of the scale, key, marks, map). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1924
open I01 P1302 P1598 P1921

variable {c : FiniteChartCode} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {U : Set ChartScales}

abbrev Ix (c : FiniteChartCode) := ℕ × RawChartKey c × MosaicMarks × PalmSample

/-- The scales of a key. -/
def sc (P : ℕ → ℝ) (i : Ix c) : ChartScales := (P1299.keyPair c (P i.1) i.2.1).1

def Adm (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (K : ℝ) (i : Ix c) : Prop :=
  (P1402.KeyFine c (P i.1) i.2.1 ∧ ok i.1 i.2.1) ∧ P1299.keyPair c (P i.1) i.2.1 ∈ P1299.tube (P1299.chunkScale c) K ∧
    H22.Live c (P i.1) i.2.2.1 i.2.2.2 ∧ rawChartKey c i.2.2.2 (P i.1) i.2.2.1 = i.2.1

/-- Whole charts with usual keys in a tube, with scales near s. -/
def Fl (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (K : ℝ) (s : ChartScales) : Filter (Ix c) :=
  comap (fun i => (i.1, sc P i)) (atTop ×ˢ 𝓝 s) ⊓ 𝓟 {i | Adm P ok K i}

theorem fl_adm {K : ℝ} {s : ChartScales} : ∀ᶠ i in Fl P ok K s, Adm P ok K i := mem_inf_of_right (mem_principal_self _)

theorem fl_pair {K : ℝ} {s : ChartScales} : Tendsto (fun i : Ix c => (i.1, sc P i)) (Fl P ok K s) (atTop ×ˢ 𝓝 s) :=
  tendsto_comap.mono_left inf_le_left
theorem fl_top {K : ℝ} {s : ChartScales} : Tendsto (fun i : Ix c => i.1) (Fl P ok K s) atTop :=
  (tendsto_fst (f := atTop) (g := 𝓝 s)).comp (fl_pair (c := c) (P := P) (ok := ok) (K := K))
theorem fl_sc {K : ℝ} {s : ChartScales} : Tendsto (sc (c := c) P) (Fl P ok K s) (𝓝 s) :=
  (tendsto_snd (f := atTop) (g := 𝓝 s)).comp (fl_pair (c := c) (P := P) (ok := ok) (K := K))

theorem from_keys {Q : ℝ → ℕ → RawChartKey c → Prop} (h : P1751.AtKeys c P ok U Q) {s : ChartScales} (hs : s ∈ U) {K : ℝ} (hK : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in Fl P ok K s, Q δ i.1 i.2.1 := by
  obtain ⟨V, o, hV, e⟩ := h s hs K hK δ hδ
  filter_upwards [fl_adm, fl_top.eventually e, fl_sc.eventually (o.mem_nhds hV)] with i h1 h2 h3
  exact h2 _ h1.1 h3 h1.2.1

theorem to_keys {q : Ix c → Prop} {s : ChartScales} {K : ℝ} (h : ∀ᶠ i in Fl P ok K s, q i) :
    ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, P1402.KeyFine c (P j) k ∧ ok j k → (P1299.keyPair c (P j) k).1 ∈ V →
      P1299.keyPair c (P j) k ∈ P1299.tube (P1299.chunkScale c) K →
      ∀ m x, H22.Live c (P j) m x → rawChartKey c x (P j) m = k → q (j, k, m, x) := by
  obtain ⟨p, hp, r, hr, h1⟩ := eventually_prod_iff.1 (eventually_comap.1 (eventually_inf_principal.1 h))
  obtain ⟨V, hV, o, m⟩ := eventually_nhds_iff.1 hr
  refine ⟨V, o, m, hp.mono fun j hj k h2 h3 h4 m' x h5 h6 => ?_⟩
  exact h1 hj (hV _ h3) (j, k, m', x) rfl ⟨h2, h4, h5, h6⟩

/-- Place of a caller in the list. -/
def pl (c : FiniteChartCode) (a : S12.Address) : ℕ := 3 * (callers c).idxOf a

section limits
variable {σ : ℕ → ChartScales → ℝ}

def payL (c : FiniteChartCode) (σ : ℕ → ChartScales → ℝ) (a : S12.Address) (s : ChartScales) : ℝ :=
  (if (a, 0) ∈ c.key.marks then (σ (pl c a) s)⁻¹ else 1) * (if readsTarget c a then (σ (pl c a + 2) s)⁻¹ else 1) *
    (σ (pl c a) s / σ (pl c a + 1) s) ^ 2

def runL (c : FiniteChartCode) (i : P1299.Nuis c) : ℝ :=
  if P1751.IsHead c i.1.val then Real.sqrt 2 / Real.sqrt Real.pi else Real.sqrt 2 / Real.sqrt Real.pi / 2

/-- The limit without the powers. -/
def restL (c : FiniteChartCode) (σ : ℕ → ChartScales → ℝ) (s : ChartScales) : ℝ :=
  Real.exp (-(σ (pl c []) s) - (σ (pl c []) s)⁻¹) * headK c * (∏ i, runL c i) * (∏ a ∈ (callers c).toFinset, payL c σ a s) *
    ∏ b ∈ kids c, (2 * σ (pl c b) s ^ 2)⁻¹

/-- The limit function: 0 if a power is left. -/
def lim (c : FiniteChartCode) (σ : ℕ → ChartScales → ℝ) (s : ChartScales) : ℝ :=
  (if expT c = 0 then 1 else 0) * (if expP c = 0 then 1 else 0) * restL c σ s

theorem rest_nonneg {s : ChartScales} : 0 ≤ restL c σ s ∨ ∃ i, σ i s ≤ 0 := by
  by_cases h : ∃ i, σ i s ≤ 0
  · exact .inr h
  · have h : ∀ i, 0 < σ i s := fun i => not_le.1 fun hi => h ⟨i, hi⟩
    left
    have h1 : ∀ i, 0 ≤ runL c i := fun i => by unfold runL; split_ifs <;> positivity
    have h2 : ∀ a, 0 ≤ payL c σ a s := fun a => by
      have := h (pl c a); have := h (pl c a + 1); have := h (pl c a + 2)
      unfold payL; split_ifs <;> positivity
    have h3 : 0 ≤ headK c := by unfold headK; split_ifs <;> norm_num
    have h4 := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => h1 i
    have h5 := Finset.prod_nonneg fun a (_ : a ∈ (callers c).toFinset) => h2 a
    unfold restL
    positivity

theorem lim_nonneg {s : ChartScales} (h : ∀ i, 0 < σ i s) : 0 ≤ lim c σ s := by
  have := (rest_nonneg (c := c) (σ := σ) (s := s)).resolve_right fun ⟨i, hi⟩ => absurd (h i) (not_lt.2 hi)
  unfold lim
  split_ifs <;> simp [this]

theorem lim_cont (h : ∀ i, ContinuousOn (σ i) U ∧ ∀ s ∈ U, 0 < σ i s) : ContinuousOn (lim c σ) U := by
  have hi : ∀ i, ContinuousOn (fun s => (σ i s)⁻¹) U := fun i => (h i).1.inv₀ fun s hs => ((h i).2 s hs).ne'
  have h2 : ∀ a, ContinuousOn (payL c σ a) U := by
    intro a
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (((h _).1.div (h _).1 fun s hs => ((h _).2 s hs).ne').pow 2)
    · split_ifs
      · exact hi _
      · exact continuousOn_const
    · split_ifs
      · exact hi _
      · exact continuousOn_const
  refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const)
    continuousOn_const) (continuousOn_finsetProd _ fun a _ => h2 a)) (continuousOn_finsetProd _ fun b _ => ?_))
  · exact Real.continuous_exp.comp_continuousOn ((h _).1.neg.sub (hi _))
  · exact (continuousOn_const.mul ((h _).1.pow 2)).inv₀ fun s hs => by
      have := (h (pl c b)).2 s hs
      change 2 * σ (pl c b) s ^ 2 ≠ 0
      positivity

theorem power_lim {ι : Type*} {L : Filter ι} {T : ι → ℝ} (hT : Tendsto T L atTop) {e : ℤ} (he : e ≤ 0) :
    Tendsto (fun i => T i ^ e) L (𝓝 (if e = 0 then 1 else 0)) := by
  split_ifs with h
  · subst h; simpa using tendsto_const_nhds
  · exact (tendsto_zpow_atTop_zero (lt_of_le_of_ne he h)).comp hT

variable {s : ChartScales} {K : ℝ} (hlim : Tendsto P atTop atTop) (hU : IsOpen U) (hS : H22.Sizes c P ok U σ) (hs : s ∈ U) (hK : 0 < K)

/-- Three perimeters of the charts of the filter. -/
def tr (P : ℕ → ℝ) (a : S12.Address) (i : Ix c) : ℕ × ℕ × ℕ := three c i.2.2.2 (P i.1) i.2.2.1 a

include hlim in
theorem scale_top : Tendsto (fun i : Ix c => P i.1) (Fl P ok K s) atTop := hlim.comp fl_top

include hU hS hs hK in
theorem size_lim (n : ℕ) (g : Ix c → ℕ) (hg : ∀ i, Adm P ok K i → (P1751.callerSizes c (P i.1) i.2.2.1 i.2.2.2)[n]? = some (g i)) :
    Tendsto (fun i => (g i : ℝ) / P i.1) (Fl P ok K s) (𝓝 (σ n s)) := by
  have h1 : Tendsto (fun i => σ n (sc P i)) (Fl P ok K s) (𝓝 (σ n s)) :=
    (((hS.1 n).1.continuousAt (hU.mem_nhds hs)).tendsto).comp fl_sc
  have h2 : Tendsto (fun i => (g i : ℝ) / P i.1 - σ n (sc P i)) (Fl P ok K s) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [from_keys hS.2 hs hK (half_pos hε), fl_adm] with i h3 h4
    rw [Real.dist_eq, sub_zero]
    exact (h3 _ _ h4.2.2.1 h4.2.2.2 n (g i) (hg i h4)).trans_lt (half_lt_self hε)
  simpa using h2.add h1

include hU hS hs hK in
theorem three_lim {a : S12.Address} (ha : a ∈ callers c) :
    Tendsto (fun i => ((tr P a i).1 : ℝ) / P i.1) (Fl P ok K s) (𝓝 (σ (pl c a) s)) ∧
    Tendsto (fun i => ((tr P a i).2.1 : ℝ) / P i.1) (Fl P ok K s) (𝓝 (σ (pl c a + 1) s)) ∧
    Tendsto (fun i => ((tr P a i).2.2 : ℝ) / P i.1) (Fl P ok K s) (𝓝 (σ (pl c a + 2) s)) := by
  have hl : (callers c)[(callers c).idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]
  have key := fun (i : Ix c) (hi : Adm P ok K i) => (sizes_eq (st_of hi.2.2.1.1)) ▸
    flat_at (three c i.2.2.2 (P i.1) i.2.2.1) (callers c) _ a hl
  exact ⟨size_lim hU hS hs hK _ _ fun i hi => (key i hi).1, size_lim hU hS hs hK _ _ fun i hi => (key i hi).2.1,
    size_lim hU hS hs hK _ _ fun i hi => (key i hi).2.2⟩

theorem cStar_inv : S03.cStar⁻¹ ^ 2 = 1/8 := by
  have : S03.cStar ^ 2 = 8 := by change Real.sqrt 8 ^ 2 = 8; exact Real.sq_sqrt (by norm_num)
  rw [inv_pow, this]; norm_num

include hlim hU hS hs hK in
theorem pay_lim {a : S12.Address} (ha : a ∈ callers c) :
    Tendsto (fun i => pay' c (P i.1) a (tr P a i)) (Fl P ok K s) (𝓝 (payL c σ a s)) := by
  obtain ⟨h1, h2, h3⟩ := three_lim hU hS hs hK ha
  have hT := scale_top (c := c) (ok := ok) (K := K) (s := s) hlim
  have p0 := (hS.1 (pl c a)).2 s hs
  have p1 := (hS.1 (pl c a + 1)).2 s hs
  have p2 := (hS.1 (pl c a + 2)).2 s hs
  have hpi := Real.pi_pos
  have h4 := (f_limit hT p1 h2).div (f_limit hT p0 h1) (by positivity)
  have e : 8 / (Real.pi ^ 2 * σ (pl c a + 1) s ^ 2) / (8 / (Real.pi ^ 2 * σ (pl c a) s ^ 2)) = (σ (pl c a) s / σ (pl c a + 1) s) ^ 2 := by
    field_simp
  rw [e] at h4
  refine Tendsto.mul (Tendsto.mul ?_ ?_) (h4.congr' ?_)
  · split_ifs
    · exact h1.inv₀ p0.ne'
    · exact tendsto_const_nhds
  · split_ifs
    · exact h3.inv₀ p2.ne'
    · exact tendsto_const_nhds
  · filter_upwards [hT.eventually_gt_atTop 1] with i hi
    have := Real.log_pos hi
    have : 0 < P i.1 := by linarith
    have := P1598.f_pos (tr P a i).1
    simp only [Pi.div_apply]
    field_simp

include hlim hU hS hs hK in
theorem cut_lim {a : S12.Address} (ha : a ∈ callers c) :
    Tendsto (fun i => cut' (P i.1) (tr P a i).1) (Fl P ok K s) (𝓝 (2 * σ (pl c a) s ^ 2)⁻¹) := by
  obtain ⟨h1, -, -⟩ := three_lim hU hS hs hK ha
  have hT := scale_top (c := c) (ok := ok) (K := K) (s := s) hlim
  have p0 := (hS.1 (pl c a)).2 s hs
  have hpi := Real.pi_pos
  have h4 := (f_limit hT p0 h1).const_mul (Real.pi ^ 2 / 2 * (1/8))
  have e : Real.pi ^ 2 / 2 * (1/8) * (8 / (Real.pi ^ 2 * σ (pl c a) s ^ 2)) = (2 * σ (pl c a) s ^ 2)⁻¹ := by field_simp
  rw [e] at h4
  refine h4.congr fun i => ?_
  unfold cut' F05.peelingTime
  rw [cStar_inv]; ring

include hlim hK in
theorem run_lim (n : P1299.Nuis c) :
    Tendsto (fun i : Ix c => run' c i.2.2.2 (P i.1) i.2.2.1 n) (Fl P ok K s) (𝓝 (runL c n)) := by
  have H : Slice (Fl P ok K s) (fun i => P i.1) (fun i => nn c i.2.2.2 (P i.1) i.2.2.1 n) (fun i => ss c i.2.2.2 (P i.1) i.2.2.1 n) K := by
    refine ⟨hK, scale_top hlim, ?_, ?_⟩ <;> filter_upwards [fl_adm] with i hi
    · have h1 := (slice_read hi.2.2.1.1.1 n).1
      rw [hi.2.2.2] at h1
      have h2 := hi.2.1 n
      rw [← h1] at h2
      exact ⟨h2.1, h2.2.1⟩
    · have h1 := (slice_read hi.2.2.1.1.1 n).2
      rw [hi.2.2.2] at h1
      have h2 := (hi.2.1 n).2.2
      rw [← h1] at h2
      exact h2
  unfold runL run' runW
  split_ifs with h
  · exact H.clt
  · exact H.clt'

include hlim hU hS hs hK in
/-- **The limit of the exact form.** -/
theorem all_lim : Tendsto (fun i : Ix c => F05.peelingTime (P i.1) ^ expT c * P i.1 ^ expP c * rest' c i.2.2.2 (P i.1) i.2.2.1)
    (Fl P ok K s) (𝓝 (lim c σ s)) := by
  by_cases hne : ∃ i, Adm P ok K i
  swap
  · have : Fl P ok K s = ⊥ := by
      rw [← empty_mem_iff_bot]
      exact fl_adm.mono fun i hi => hne ⟨i, hi⟩
    rw [this]; exact tendsto_bot
  obtain ⟨i₀, h₀⟩ := hne
  obtain ⟨e1, e2⟩ := exps_le (st_of h₀.2.2.1.1)
  have hr := (blue_root (st_of h₀.2.2.1.1) (live_blue h₀.2.2.1)).1
  have hT := scale_top (c := c) (ok := ok) (K := K) (s := s) hlim
  refine Tendsto.mul (Tendsto.mul (power_lim (P873.peelingTime_atTop.comp hT) e1) (power_lim hT e2)) ?_
  refine Tendsto.mul (Tendsto.mul (Tendsto.mul (Tendsto.mul ?_ tendsto_const_nhds) (tendsto_finsetProd _ fun n _ => run_lim hlim hK n))
    (tendsto_finsetProd _ fun a ha => pay_lim hlim hU hS hs hK (List.mem_toFinset.1 ha)))
    (tendsto_finsetProd _ fun b hb => cut_lim hlim hU hS hs hK (mem_kids.1 hb).1)
  have h1 := (three_lim hU hS hs hK hr).1
  have p0 := (hS.1 (pl c [])).2 s hs
  refine ((Real.continuous_exp.tendsto _).comp (h1.neg.sub (h1.inv₀ p0.ne'))).congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0, h1.eventually (lt_mem_nhds p0)] with i h2 h3
  have h4 : 0 < (tr P [] i).1 := by
    have := (div_pos_iff_of_pos_right h2).1 h3
    exact_mod_cast this
  change _ = P i.1 * perimeterDensity (P i.1) (tr P [] i).1
  unfold perimeterDensity
  rw [ite_eq_left ⟨h2, h4⟩, mul_div_cancel₀ _ h2.ne']
  simp only [Function.comp_apply, inv_div]

end limits
end CriticalFK.P1924

open CriticalFK CriticalFK.P1924 CriticalFK.P1302 CriticalFK.I01 in
/-- **`H22.Gap6`.** Given the perimeters, the key part is h(S) * `gaussRatio` * `unitWeight`. -/
theorem CriticalFK.P1924.Gap6_of : CriticalFK.H22.Gap6 := by
  intro c hc bound P hP hlim ok U σ hok hU hS
  refine ⟨ok, lim c σ, U, hok, hU, lim_cont hS.1, fun s hs => lim_nonneg fun i => (hS.1 i).2 s hs, ?_⟩
  intro s hs K hK δ hδ
  obtain ⟨cl, C, hcl, hC, hgb⟩ := P1402.gauss_bounds (ι := P1299.Nuis c) hK
  have h1 := all_lim (K := K) hlim hU.1 hS hs hK
  have h2 : Tendsto (fun i => lim c σ (sc P i)) (Fl P ok K s) (𝓝 (lim c σ s)) :=
    (((lim_cont hS.1).continuousAt (hU.1.mem_nhds hs)).tendsto).comp fl_sc
  have h3 := h1.sub h2
  rw [sub_self] at h3
  have h4 := Metric.tendsto_nhds.1 h3 (δ / C) (by positivity)
  have hz : ∀ᶠ i in Fl P ok K s, ∀ a ∈ (callers c).toFinset, (tr P a i).1 ≠ 0 ∧ (tr P a i).2.2 ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun a ha => ?_
    obtain ⟨q1, -, q3⟩ := three_lim hU.1 hS hs hK (List.mem_toFinset.1 ha)
    filter_upwards [q1.eventually (lt_mem_nhds ((hS.1 _).2 s hs)), q3.eventually (lt_mem_nhds ((hS.1 _).2 s hs))] with i r1 r3
    constructor
    · intro h; rw [h] at r1; simp at r1
    · intro h; rw [h] at r3; simp at r3
  refine to_keys (q := fun i => P1751.keyPart c (P i.1) i.2.2.1 i.2.2.2 ≠ ∞ ∧
    |(P1751.keyPart c (P i.1) i.2.2.1 i.2.2.2).toReal - lim c σ (P1299.keyPair c (P i.1) i.2.1).1 *
      P1299.gaussRatio (P1299.chunkScale c (P1299.keyPair c (P i.1) i.2.1).1) (P1299.keyPair c (P i.1) i.2.1).2 * P1751.unitWeight c (P i.1) i.2.1| ≤
        δ * P1751.unitWeight c (P i.1) i.2.1) ?_
  filter_upwards [fl_adm, h4, hz] with i hi r1 r2
  have G := P1921.st_of hi.2.2.1.1
  refine ⟨keyPart_ne_top hc G fun a ha => r2 a (List.mem_toFinset.2 ha), ?_⟩
  have hn : ∀ n, nn c i.2.2.2 (P i.1) i.2.2.1 n ≠ 0 := fun n => (G.runs_pos' n.1).ne'
  have hu := P1751.unitWeight_nonneg (c := c) (hP i.1) i.2.1
  have hg := hgb _ _ hi.2.1
  rw [keyPart_form hc (hP i.1) G (live_blue hi.2.2.1) hn, hi.2.2.2]
  rw [Real.dist_eq, sub_zero] at r1
  set u := P1751.unitWeight c (P i.1) i.2.1
  set g := P1299.gaussRatio (P1299.chunkScale c (P1299.keyPair c (P i.1) i.2.1).1) (P1299.keyPair c (P i.1) i.2.1).2
  set R := F05.peelingTime (P i.1) ^ expT c * P i.1 ^ expP c * rest' c i.2.2.2 (P i.1) i.2.2.1
  have hg0 : 0 ≤ g := hcl.le.trans hg.1
  change |u * g * R - lim c σ (sc P i) * g * u| ≤ δ * u
  rw [show u * g * R - lim c σ (sc P i) * g * u = u * (g * (R - lim c σ (sc P i))) by ring, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hg0]
  calc _ ≤ u * (C * (δ / C)) := by gcongr; exact hg.2
    _ = _ := by field_simp

#print axioms CriticalFK.P1924.Gap6_of
