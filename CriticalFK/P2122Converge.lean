import CriticalFK.P2122After

/-! P2122: **the state behind a moving piece converges** (`after_converges`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 P564 P1192 F14

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem near_of {f : (Fin 10 → ℝ) → ℝ} {l : Fin 10 → ℝ} (hf : ContinuousAt f l) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 l, |f y - f l| < ε := by
  simpa [Real.dist_eq] using hf.eventually (Metric.ball_mem_nhds _ hε)

theorem after_converges (hP : Tendsto p.scale atTop atTop)
    (hreal : Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2)
    {t : ℕ} (ht : Moves c t) (hb : PointConverges p c bound s (beforePoint c t))
    (hr : Reads p c bound s t) (ha : Apart p c bound s t) (hm : Marks p c bound s) :
    PointConverges p c bound s (afterPoint c t) := by
  obtain ⟨g,hg⟩ := hb
  rcases (sure p c bound s).eq_or_neBot with hbot | hne
  · have all : ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A := fun A =>
      (sure_iff p c bound s).1 (by rw [hbot]; exact eventually_bot)
    exact ⟨g,hg.1,hg.2.1,fun ε _ => all _⟩
  obtain ⟨α,β,hαβ⟩ := hr
  obtain ⟨hS,⟨⟨a1,a2,a3,a4,a5,a6⟩,hlive,hmar⟩,-⟩ := id hg
  set l := limitOf g α β with hl
  have l0 : l 0 = g.lo := rfl
  have l1 : l 1 = g.hi := rfl
  have l2 : l 2 = g.start := rfl
  have l3 : l 3 = g.slope := rfl
  have l4 : l 4 = g.size := rfl
  have l5 : l 5 = α .left := rfl
  have l6 : l 6 = α .right := rfl
  have l7 : l 7 = β .left := rfl
  have l8 : l 8 = β .right := rfl
  have l9 : l 9 = 0 := rfl
  have snap := fun {U : Set (Fin 10 → ℝ)} (hU : ∀ᶠ y in 𝓝 l, y ∈ U) => snap_limit hP hreal ht hg hαβ hU
  have npos : ∀ {f : ℕ × (Ω × MosaicMarks) → ℝ} {r}, Tendsto f (sure p c bound s) (𝓝 r) → (∀ᶠ e in sure p c bound s, 0 ≤ f e) → 0 ≤ r :=
    fun h1 h2 => ge_of_tendsto h1 h2
  have hPe : ∀ᶠ e in sure p c bound s, 0 < p.scale e.1 := (snap (U := univ) (.of_forall fun _ => trivial)).mono
    fun e ⟨_,_,_,_,_,_,_,_,h,_⟩ => h.scale
  have α0 : ∀ σ, 0 ≤ α σ := fun σ => npos (hαβ σ).1 (hPe.mono fun e he => by unfold scaled; positivity)
  have β0 : ∀ σ, 0 ≤ β σ := fun σ => npos (hαβ σ).2 (hPe.mono fun e he => by unfold scaled; positivity)
  have hk0 : 0 < l 3 * l 4 := by rw [l3, l4]; positivity
  have y3 : ∀ᶠ y in 𝓝 l, 0 < y 3 := (continuous_apply 3).continuousAt.eventually (lt_mem_nhds (show 0 < l 3 by rw [l3]; exact a5))
  have use : ∀ σ, (∀ ε : ℝ, 0 < ε → ∀ᶠ e in sure p c bound s, ∃ k b, (b,k+1) ∈ c.key.marks ∧
      gapAt c t k σ (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 < ε) → False := fun σ h => by
    obtain ⟨ε,h1,h2⟩ := ha σ
    exact h2 (h ε h1)
  -- the target
  have tar : ∀ σ, edgeR σ l ≤ firstR l → lastR l ≤ edgeR σ l → False := by
    intro σ h1 h2
    refine use σ fun ε hε => ?_
    refine (snap (y3.and ((near_of firstR_cont.continuousAt (half_pos hε)).and ((near_of lastR_cont.continuousAt (half_pos hε)).and
      (near_of (edgeR_cont σ).continuousAt (half_pos hε)))))).mono ?_
    rintro e ⟨d,B,B',T,lo,n,st,y,h,q1,q2,q3,q4⟩
    obtain ⟨k,b,k1,k2⟩ := h.target_gap σ
    obtain ⟨t1,t2⟩ := h.target q1
    refine ⟨k,b,k1,?_⟩
    rw [k2]
    rw [abs_lt] at q2 q3 q4 ⊢
    constructor <;> linarith [q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have hstop : 0 < (g.hi - g.lo) * g.slope * g.size := by have := sub_pos.2 a2; positivity
  have hfl : firstR l = max (g.start * g.size) (α .left) := by simp [firstR, l2, l4, l5, l9]
  have hll : lastR l = min (g.start * g.size + (g.hi - g.lo) * g.slope * g.size) (g.size - α .right) := by simp [lastR, l0, l1, l2, l3, l4, l6]
  have eL : edgeR .left l = α .left := rfl
  have eR : edgeR .right l = g.size - α .right := rfl
  have hlt : firstR l < lastR l := by
    by_contra hge
    push Not at hge
    rcases le_total (g.start * g.size) (α .left) with q | q
    · rw [max_eq_right q] at hfl
      exact tar .left (by rw [eL, hfl]) (by rw [eL, ← hfl]; exact hge)
    · rw [max_eq_left q] at hfl
      have h3 : lastR l = g.size - α .right := by
        rcases min_choice (g.start * g.size + (g.hi - g.lo) * g.slope * g.size) (g.size - α .right) with q' | q'
        · rw [q'] at hll; linarith
        · rw [hll, q']
      exact tar .right (by rw [eR, ← h3]; exact hge) (by rw [eR, h3])
  have b1 : α .left ≤ firstR l := hfl ▸ le_max_right _ _
  have b2 : g.start * g.size ≤ firstR l := hfl ▸ le_max_left _ _
  have b3 : lastR l ≤ g.size - α .right := hll ▸ min_le_right _ _
  have b4 : lastR l ≤ g.start * g.size + (g.hi - g.lo) * g.slope * g.size := hll ▸ min_le_left _ _
  have hlen : lenR l = g.size - α .left - α .right + β .left + β .right := rfl
  have hS' : 0 < lenR l := by have := β0 .left; have := β0 .right; linarith
  have hks : 0 < g.slope * g.size := by positivity
  have hlo : loR l = g.lo + (firstR l - g.start * g.size) / (g.slope * g.size) := rfl
  have hhi : hiR l = g.lo + (lastR l - g.start * g.size) / (g.slope * g.size) := rfl
  have hst : stR l = (firstR l - α .left + β .left) / lenR l := rfl
  have hsl : slR l = g.slope * g.size / lenR l := rfl
  have c1 : g.lo ≤ loR l := by rw [hlo]; have := div_nonneg (sub_nonneg.2 b2) hks.le; linarith
  have c2 : loR l < hiR l := by rw [hlo, hhi]; gcongr
  have c3 : hiR l ≤ g.hi := by
    rw [hhi]
    have : (lastR l - g.start * g.size) / (g.slope * g.size) ≤ g.hi - g.lo := (div_le_iff₀ hks).2 (by linarith)
    linarith
  let g' : EntryFrame := { g with size := lenR l, lo := loR l, hi := hiR l, start := stR l, slope := slR l }
  refine ⟨g',hS',⟨⟨a1.trans c1,c2,c3.trans a3,?_,?_,?_⟩,hlive,?_⟩,?_⟩
  · change 0 ≤ stR l
    rw [hst]; have := β0 .left; exact div_nonneg (by linarith) hS'.le
  · change 0 < slR l
    rw [hsl]; positivity
  · change stR l + slR l * (hiR l - loR l) ≤ 1
    have : stR l + slR l * (hiR l - loR l) = (lastR l - α .left + β .left) / lenR l := by
      rw [hst, hsl, hlo, hhi]; field_simp; ring
    rw [this, div_le_one hS']
    have := β0 .right; linarith
  · -- the marked labels
    intro k hk
    change (g.pool,k+1) ∈ c.key.marks at hk
    obtain ⟨r,hr⟩ := hm g.pool k hk
    set u := r / (l 3 * l 4) with hu
    -- number and label converge
    have num : ∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (Fin 10 → ℝ)}, (∀ᶠ y in 𝓝 l, y ∈ U) → ∀ᶠ e in sure p c bound s, ∃ d B B' T lo n st y,
        Snap c t g (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 d B B' T lo n st y ∧ y ∈ U ∧ 0 < y 3 ∧
        |(birthMarkValue (p.finite e.1 e.2.1) (g.pool,k+1) : ℝ) / p.scale e.1 - r| < ε ∧ |poolLabel (p.finite e.1 e.2.1) g.pool k - u| < ε := by
      intro ε hε U hU
      have hc : ContinuousAt (fun q : ℝ × (Fin 10 → ℝ) => q.1 / (q.2 3 * q.2 4)) (r,l) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hk0.ne'
      have h1 := hc.eventually (Metric.ball_mem_nhds _ hε)
      rw [nhds_prod_eq] at h1
      obtain ⟨A,hA,V,hV,hAV⟩ := eventually_prod_iff.1 h1
      have h2 := hr.eventually (hA.and (Metric.ball_mem_nhds _ hε))
      filter_upwards [h2, snap (hU.and (hV.and y3))] with e e1 e2
      obtain ⟨d,B,B',T,lo,n,st,y,h,q1,q2,q3⟩ := e2
      refine ⟨d,B,B',T,lo,n,st,y,h,q1,q3,by simpa [scaled, Real.dist_eq] using e1.2,?_⟩
      rw [h.label q3 k]
      simpa [scaled, Real.dist_eq] using hAV e1.1 q2
    -- an end of the old arc is not the limit
    have old : u ≠ g.lo ∧ u ≠ g.hi := by
      obtain ⟨ε,hε,h1⟩ := hmar k hk
      constructor
      · intro hq
        obtain ⟨e,e1,d,B,B',T,lo,n,st,y,h,-,-,-,q⟩ := (((sure_iff p c bound s).2 h1).and (num hε (U := univ) (.of_forall fun _ => trivial))).exists
        rw [hq] at q; exact absurd q (not_lt.2 e1.1)
      · intro hq
        obtain ⟨e,e1,d,B,B',T,lo,n,st,y,h,-,-,-,q⟩ := (((sure_iff p c bound s).2 h1).and (num hε (U := univ) (.of_forall fun _ => trivial))).exists
        rw [hq] at q; exact absurd q (not_lt.2 e1.2)
    -- an end of the survivors is not the limit
    have inn : ∀ σ, g.lo < u → u < g.hi → g.start * g.size + (u - g.lo) * (g.slope * g.size) = edgeR σ l → False := by
      intro σ h1 h2 h3
      refine use σ fun ε hε => ?_
      let G : (Fin 10 → ℝ) → ℝ := fun y => y 2 * y 4 - y 0 * (y 3 * y 4) - edgeR σ y
      have hG : Continuous G := by have := edgeR_cont σ; simp only [G]; fun_prop
      have hGl : G l = - r := by
        have hr' : r = u * (g.slope * g.size) := by rw [hu, l3, l4]; field_simp
        simp only [G, l0, l2, l3, l4, ← h3]; rw [hr']; ring
      obtain ⟨η,hη,i1,i2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (u - g.lo)/2 ∧ η ≤ (g.hi - u)/2 :=
        ⟨min ((u - g.lo)/2) ((g.hi-u)/2),lt_min (by linarith) (by linarith),min_le_left _ _,min_le_right _ _⟩
      refine (num (lt_min (half_pos hε) hη) ((near_of (continuous_apply 0).continuousAt hη).and
        ((near_of (continuous_apply 1).continuousAt hη).and (near_of hG.continuousAt (half_pos hε))))).mono ?_
      rintro e ⟨d,B,B',T,lo,n,st,y,h,⟨q1,q2,q3⟩,q4,q5,q6⟩
      rw [abs_lt] at q1 q2 q3 q5 q6
      have j1 := min_le_left (ε/2) η; have j2 := min_le_right (ε/2) η
      refine ⟨k,g.pool,hk,?_⟩
      rw [h.label_gap q4 (by linarith [q1.2, q6.1]) (by linarith [q2.1, q6.2]) σ, abs_lt]
      rw [hGl] at q3
      simp only [G] at q3
      constructor <;> linarith [q3.1, q3.2, q5.1, q5.2]
    have ulo : u ≠ loR l := by
      intro hq
      rcases le_total (α .left) (g.start * g.size) with q | q
      · rw [max_eq_left q] at hfl
        exact old.1 (by rw [hq, hlo, hfl]; simp)
      · rw [max_eq_right q] at hfl
        refine inn .left (lt_of_le_of_ne (hq ▸ c1) old.1.symm) (hq ▸ c2.trans_le c3) ?_
        rw [hq, hlo, hfl, eL]; field_simp; ring
    have uhi : u ≠ hiR l := by
      intro hq
      rcases le_total (g.start * g.size + (g.hi - g.lo) * g.slope * g.size) (g.size - α .right) with q | q
      · rw [min_eq_left q] at hll
        exact old.2 (by rw [hq, hhi, hll]; field_simp; ring)
      · rw [min_eq_right q] at hll
        refine inn .right (hq ▸ c1.trans_lt c2) (lt_of_le_of_ne (hq ▸ c3) old.2) ?_
        rw [hq, hhi, hll, eR]; field_simp; ring
    obtain ⟨η,hη,i1,i2⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ |u - loR l| ∧ 2 * η ≤ |u - hiR l| :=
      ⟨min |u - loR l| |u - hiR l| / 2,half_pos (lt_min (abs_pos.2 (sub_ne_zero.2 ulo)) (abs_pos.2 (sub_ne_zero.2 uhi))),
        by linarith [min_le_left |u - loR l| |u - hiR l|],by linarith [min_le_right |u - loR l| |u - hiR l|]⟩
    refine ⟨η,hη,(sure_iff p c bound s).1 ((num hη (U := univ) (.of_forall fun _ => trivial)).mono ?_)⟩
    rintro e ⟨d,B,B',T,lo,n,st,y,h,-,-,-,q⟩
    have k1 := abs_sub_abs_le_abs_sub (u - loR l) (poolLabel (p.finite e.1 e.2.1) g.pool k - loR l)
    have k2 := abs_sub_abs_le_abs_sub (u - hiR l) (poolLabel (p.finite e.1 e.2.1) g.pool k - hiR l)
    rw [sub_sub_sub_cancel_right, abs_sub_comm u (poolLabel _ _ _)] at k1 k2
    change η ≤ |poolLabel (p.finite e.1 e.2.1) g.pool k - loR l| ∧ η ≤ |poolLabel (p.finite e.1 e.2.1) g.pool k - hiR l|
    constructor <;> linarith
  · intro ε hε
    have o1 : ∀ᶠ y in 𝓝 l, firstR y < lastR y :=
      (firstR_cont.continuousAt.sub lastR_cont.continuousAt).eventually (gt_mem_nhds (sub_neg.2 hlt)) |>.mono fun y hy => sub_neg.1 hy
    refine (sure_iff p c bound s).1 ((snap (y3.and (o1.and ((near_of lenR_cont.continuousAt hε).and ((near_of (loR_cont hk0.ne') hε).and
      ((near_of (hiR_cont hk0.ne') hε).and ((near_of (stR_cont hS'.ne') hε).and (near_of (slR_cont hS'.ne') hε)))))))).mono ?_)
    rintro e ⟨d,B,B',T,lo,n,st,y,h,q1,q2,q3,q4,q5,q6,q7⟩
    exact h.near q1 q2 rfl rfl rfl q3 q4 q5 q6 q7

end CriticalFK.P2122
