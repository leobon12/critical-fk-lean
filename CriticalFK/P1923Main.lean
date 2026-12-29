import CriticalFK.P1923Birth
import CriticalFK.P1923Defs

/-! P1923: the assembly. From the matching, the sizes at birth and the ledger, the entries of `callerSizes` are P times linear
forms up to P^(3/4); off the zero sets of these forms the function σ is continuous. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1923
open I01 P1402

/-- Linear forms have no atom at 0 in the limit laws. -/
def Spread : Prop := OnScales fun c _ P => ∀ w : Fin c.firsts → ℝ, w ≠ 0 → ∀ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ → R₀ {s | lin c w s = 0} = 0

def CalmLaw : Prop := OnScales fun c _ P => IsOpen (Calm c) ∧ ∀ R₀ : Measure ChartScales,
  S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀ →
    R₀ ({s | lin c (centralForm c) s ≠ 0} \ Calm c) = 0

def BirthSizes : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ C : ℝ, ∀ P : ℝ, 1 < P → ∀ m x, H22.Whole c P m x →
  KeyTypical c P (rawChartKey c x P m) → ∀ J, Cuts c P m x J → ∀ a ∈ P1302.callers c,
    (∃ i, birthForm c J a i ≠ 0 ∧ ledgerForm c a i = 0) ∧
    |(P1598.perim x a 0 : ℝ) - P * lin c (birthForm c J a) (keyScales c P (rawChartKey c x P m))| ≤ C * P ^ (3/4 : ℝ)

def Ledger : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ C : ℝ, ∀ P : ℝ, 1 < P → ∀ m x, H22.Whole c P m x →
  Apart c P m x → ∀ a ∈ P1302.callers c, (mosaicCaller x a).isSome ∧
    |(lastPerim c P m x a : ℝ) - P1598.perim x a 0 -
      P * lin c (ledgerForm c a) (keyScales c P (rawChartKey c x P m))| ≤ C

theorem flat_get {α : Type} (g : α → ℕ × ℕ × ℕ) : ∀ (l : List α) (i n : ℕ),
    (l.flatMap fun a => [(g a).1, (g a).2.1, (g a).2.2])[i]? = some n →
    ∃ a, l[i / 3]? = some a ∧ n = match i % 3 with | 0 => (g a).1 | 1 => (g a).2.1 | _ => (g a).2.2
  | [], i, n, h => by simp at h
  | a :: l, 0, n, h => ⟨a, rfl, by simpa using h.symm⟩
  | a :: l, 1, n, h => ⟨a, rfl, by simpa using h.symm⟩
  | a :: l, 2, n, h => ⟨a, rfl, by simpa using h.symm⟩
  | a :: l, i + 3, n, h => by
    obtain ⟨b, h1, h2⟩ := flat_get g l i n (by simpa using h)
    refine ⟨b, ?_, ?_⟩
    · rw [show (i + 3) / 3 = i / 3 + 1 by omega]; simpa using h1
    · rw [show (i + 3) % 3 = i % 3 by omega]; exact h2

/-- **Each entry of `callerSizes` is P times its form, up to P^(3/4).** -/
theorem entry_close {c : FiniteChartCode} {f : S12.Address → S12.Address} {C₁ C₂ P : ℝ} (hP : 1 < P) {m : MosaicMarks} {x : PalmSample}
    {J : S12.Address → ℕ} (hx : c.Realized x P m)
    (hf : ∀ a, P1302.readsTarget c a → f a ∈ P1302.callers c ∧ poolBirth x a = f a ∧ ∃ j, targetPoolIndex x a = some j)
    (hb : ∀ a ∈ P1302.callers c, (∃ i, birthForm c J a i ≠ 0 ∧ ledgerForm c a i = 0) ∧
      |(P1598.perim x a 0 : ℝ) - P * lin c (birthForm c J a) (keyScales c P (rawChartKey c x P m))| ≤ C₁ * P ^ (3/4 : ℝ))
    (hl : ∀ a ∈ P1302.callers c, (mosaicCaller x a).isSome ∧ |(lastPerim c P m x a : ℝ) - P1598.perim x a 0 -
      P * lin c (ledgerForm c a) (keyScales c P (rawChartKey c x P m))| ≤ C₂)
    {i n : ℕ} (hn : (P1751.callerSizes c P m x)[i]? = some n) :
    i < 3 * (P1302.callers c).length ∧ entry c f J i ≠ 0 ∧
      |(n : ℝ) - P * lin c (entry c f J i) (keyScales c P (rawChartKey c x P m))| ≤ (|C₁| + |C₂|) * P ^ (3/4 : ℝ) := by
  set k := rawChartKey c x P m
  set e := P ^ (3/4 : ℝ)
  have he : 1 ≤ e := Real.one_le_rpow hP.le (by norm_num)
  have h1 : C₁ * e ≤ (|C₁| + |C₂|) * e :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₂]) (by linarith)
  have h2 : C₁ * e + C₂ ≤ (|C₁| + |C₂|) * e := by
    nlinarith [le_abs_self C₁, le_abs_self C₂, abs_nonneg C₂, mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : (0:ℝ) ≤ e),
      mul_le_mul_of_nonneg_left he (abs_nonneg C₂)]
  let g : S12.Address → ℕ × ℕ × ℕ := fun a =>
    ((((mosaicCaller x a).map fun d => P1302.codeOf x.2.1 d (P1302.stopStep c x P m a) (P1302.entered c x a)
        (decide ((a,0) ∈ c.key.marks)) (decide (P1302.readsTarget c a)))).map fun o =>
      (o.size, o.rest.1, (o.target.map (·.1)).getD o.size)).getD (0,0,0)
  have hg : P1751.callerSizes c P m x = (P1302.callers c).flatMap fun a => [(g a).1, (g a).2.1, (g a).2.2] := by
    simp only [P1751.callerSizes, P1302.chartCode, List.flatMap_map]
    congr 1
    funext a
    simp only [g]
    cases mosaicCaller x a <;> rfl
  rw [hg] at hn
  obtain ⟨a, ha, rfl⟩ := flat_get g _ _ _ hn
  have ham := List.mem_of_getElem? ha
  have hlen := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨by omega, ?_⟩
  obtain ⟨⟨q, hq1, hq2⟩, hb2⟩ := hb a ham
  obtain ⟨hs, hl2⟩ := hl a ham
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
  have g1 : (g a).1 = P1598.perim x a 0 := by
    simp only [g, hd]
    exact P1598.code_size (L := P1302.stopStep c x P m a) (E := P1302.entered c x a)
      (s := decide ((a,0) ∈ c.key.marks)) (t := decide (P1302.readsTarget c a)) hd
  have g2 : (g a).2.1 = lastPerim c P m x a := by simp only [g, hd]; exact P1598.rest_size hd
  have g3 : (g a).2.2 = if P1302.readsTarget c a then P1598.perim x (f a) 0 else P1598.perim x a 0 := by
    split_ifs with hr
    · obtain ⟨-, k2, j, k3⟩ := hf a hr
      rw [← k2, ← P1598.birth_perim hx ham hd]
      rw [← P1598.index_eq hd] at k3
      simp [g, hd, P1302.codeOf, hr, k3]
    · rw [← P1598.code_size (L := P1302.stopStep c x P m a) (E := P1302.entered c x a)
        (s := decide ((a,0) ∈ c.key.marks)) (t := decide (P1302.readsTarget c a)) hd]
      simp [g, hd, P1302.codeOf, hr]
  unfold entry
  rw [ha]
  have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;> simp only [h3]
  · exact ⟨fun h => hq1 (congrFun h q), by rw [g1]; exact hb2.trans h1⟩
  · refine ⟨fun h => hq1 (by have := congrFun h q; simpa [hq2] using this), ?_⟩
    rw [g2, lin_add]
    refine le_trans ?_ h2
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hb2 hl2))
    congr 1; ring
  · rw [g3]
    split_ifs with hr
    · obtain ⟨⟨q', hq', -⟩, hb'⟩ := hb _ (hf a hr).1
      exact ⟨fun h => hq' (congrFun h q'), hb'.trans h1⟩
    · exact ⟨fun h => hq1 (congrFun h q), hb2.trans h1⟩

/-- **The assembly.** -/
theorem sizes_of (h1 : Spread) (h2 : CalmLaw) (h3 : Matching) (h4 : BirthSizes) (h5 : Ledger) : H22.Gap5 := by
  intro c hc bound P hP hlim
  obtain ⟨J, W, hJ, hW, hcen, hM⟩ := h3 c hc bound P hP hlim
  obtain ⟨hCo, hCn⟩ := h2 c hc bound P hP hlim
  obtain ⟨C₁, hB⟩ := h4 c hc
  obtain ⟨C₂, hL⟩ := h5 c hc
  obtain ⟨f, hf⟩ := birth_name c
  have hS := h1 c hc bound P hP hlim
  set L := 3 * (P1302.callers c).length
  let E : Finset (Fin c.firsts → ℝ) := ((hJ.toFinset ×ˢ Finset.range L).image fun p => entry c f p.1 p.2).filter (· ≠ 0)
  let W' := W ∪ E
  have hW' : ∀ w ∈ W', w ≠ 0 := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hW w h
    · exact (Finset.mem_filter.1 h).2
  let U : Set ChartScales := Calm c ∩ {s | ∀ w ∈ W', lin c w s ≠ 0}
  have hUW : IsOpen {s | ∀ w ∈ W', lin c w s ≠ 0} := by
    have : {s | ∀ w ∈ W', lin c w s ≠ 0} = ⋂ w ∈ W', {s | lin c w s ≠ 0} := by ext s; simp
    rw [this]
    exact isOpen_biInter_finset fun w _ => isOpen_ne_fun (lin_continuous c w) continuous_const
  have hUo : IsOpen U := hCo.inter hUW
  let σ : ℕ → ChartScales → ℝ := fun i s => if 0 < lin c (entry c f (J s) i) s then lin c (entry c f (J s) i) s else 1
  have hE : ∀ s ∈ U, ∀ i < L, entry c f (J s) i ≠ 0 → lin c (entry c f (J s) i) s ≠ 0 := by
    intro s hs i hi h0
    exact hs.2 _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(J s, i),
      Finset.mem_product.2 ⟨hJ.mem_toFinset.2 ⟨s, rfl⟩, Finset.mem_range.2 hi⟩, rfl⟩, h0⟩))
  have hMs : ∀ s ∈ U, _ := fun s hs => hM s hs.1 fun w hw => hs.2 w (Finset.mem_union_left _ hw)
  have hbig : ∀ (J' : S12.Address → ℕ) (i : ℕ), L ≤ i → entry c f J' i = 0 := by
    intro J' i hi
    unfold entry
    rw [List.getElem?_eq_none (by omega)]
  refine ⟨fun _ _ => True, U, σ, ?_, ⟨hUo, fun R₀ hR => ?_⟩, fun i => ⟨fun s hs => ?_, fun s _ => ?_⟩, ?_⟩
  · simp [Usual]
  · have hsub : Uᶜ ⊆ ({s | lin c (centralForm c) s ≠ 0} \ Calm c) ∪ ⋃ w ∈ W', {s | lin c w s = 0} := by
      intro s hs
      by_cases h : ∀ w ∈ W', lin c w s ≠ 0
      · exact .inl ⟨h _ (Finset.mem_union_left _ hcen), fun h' => hs ⟨h', h⟩⟩
      · push Not at h
        obtain ⟨w, hw, h⟩ := h
        exact .inr (mem_iUnion₂.2 ⟨w, hw, h⟩)
    refine measure_mono_null hsub (measure_union_null (hCn R₀ hR) ?_)
    exact (measure_biUnion_null_iff W'.countable_toSet).2 fun w hw => hS w (hW' w hw) R₀ hR
  · refine ContinuousAt.continuousWithinAt ?_
    have hJs := (hMs s hs).1
    have hlc := (lin_continuous c (entry c f (J s) i)).continuousAt (x := s)
    by_cases h0 : 0 < lin c (entry c f (J s) i) s
    · refine hlc.congr ?_
      filter_upwards [hJs, hlc.eventually (lt_mem_nhds h0)] with s' h h'
      simp only [σ, h, ite_eq_left h']
    · have : ∀ᶠ s' in 𝓝 s, ¬ 0 < lin c (entry c f (J s) i) s' := by
        by_cases hz : entry c f (J s) i = 0
        · exact .of_forall fun s' => by rw [hz, lin_zero]; exact lt_irrefl _
        · have hi : i < L := by by_contra h; exact hz (hbig _ _ (not_lt.1 h))
          have h1 := lt_of_le_of_ne (not_lt.1 h0) (hE s hs i hi hz)
          filter_upwards [hlc.eventually (gt_mem_nhds h1)] with s' h using not_lt.2 h.le
      refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [hJs, this] with s' h h'
      simp only [σ, h, ite_eq_right h']
  · dsimp only [σ]
    split_ifs with h
    · exact h
    · exact one_pos
  · intro s hs K _ δ hδ
    obtain ⟨hJs, V, hVo, hsV, hV⟩ := hMs s hs
    let G : Set ChartScales := {s' | J s' = J s ∧ ∀ i < L, entry c f (J s) i ≠ 0 →
      (0 < lin c (entry c f (J s) i) s → 0 < lin c (entry c f (J s) i) s') ∧
      (lin c (entry c f (J s) i) s < 0 → lin c (entry c f (J s) i) s' < lin c (entry c f (J s) i) s / 2)}
    have hG : G ∈ 𝓝 s := by
      refine hJs.and ((eventually_all_finite (Set.finite_lt_nat L)).2 fun i _ => ?_)
      have hlc := (lin_continuous c (entry c f (J s) i)).continuousAt (x := s)
      refine eventually_imp_distrib_left.2 fun _ => (eventually_imp_distrib_left.2 fun h => ?_).and
        (eventually_imp_distrib_left.2 fun h => ?_)
      · exact hlc.eventually (lt_mem_nhds h)
      · exact hlc.eventually (gt_mem_nhds (by linarith))
    obtain ⟨V', hV'G, hV'o, hsV'⟩ := mem_nhds_iff.1 hG
    have hsmall : Tendsto (fun j => (|C₁| + |C₂|) * P j ^ (3/4 : ℝ) / P j) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).comp hlim).const_mul (|C₁| + |C₂|)
      rw [mul_zero] at h
      refine h.congr fun j => ?_
      have h0 : 0 < P j := by linarith [hP j]
      simp only [Function.comp]
      rw [mul_div_assoc]
      congr 1
      rw [show (-(1/4) : ℝ) = 3/4 - 1 by norm_num, Real.rpow_sub_one h0.ne']
    refine ⟨V ∩ V', hVo.inter hV'o, ⟨hsV, hsV'⟩, ?_⟩
    have hneg : ∀ᶠ j in atTop, ∀ i < L, lin c (entry c f (J s) i) s < 0 →
        (|C₁| + |C₂|) * P j ^ (3/4 : ℝ) / P j < - lin c (entry c f (J s) i) s / 2 := by
      refine (eventually_all_finite (Set.finite_lt_nat L)).2 fun i _ => eventually_imp_distrib_left.2 fun h => ?_
      exact hsmall.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hV, hneg, hsmall.eventually (gt_mem_nhds hδ)] with j hVj hnj hδj k hk hkV _ m x hx hxk i n hn
    subst hxk
    obtain ⟨hA, hCut⟩ := hVj _ hk.1 hkV.1 m x hx.1 rfl
    obtain ⟨hiL, hne, hcl⟩ := entry_close (hP j) hx.1.1 (hf _ m x hx.1.1) (hB _ (hP j) m x hx.1 hk.1.2 _ hCut)
      (hL _ (hP j) m x hx.1 hA) hn
    obtain ⟨hJk, hsg⟩ : keyScales c (P j) (rawChartKey c x (P j) m) ∈ G := hV'G hkV.2
    have h0 : 0 < P j := by linarith [hP j]
    have hcl' : |(n : ℝ) / P j - lin c (entry c f (J s) i) (keyScales c (P j) (rawChartKey c x (P j) m))| ≤
        (|C₁| + |C₂|) * P j ^ (3/4 : ℝ) / P j := by
      rw [show (n : ℝ) / P j - lin c (entry c f (J s) i) (keyScales c (P j) (rawChartKey c x (P j) m)) =
        (n - P j * lin c (entry c f (J s) i) (keyScales c (P j) (rawChartKey c x (P j) m))) / P j by field_simp,
        abs_div, abs_of_pos h0]
      exact div_le_div_of_nonneg_right hcl h0.le
    change |(n : ℝ) / P j - σ i (keyScales c (P j) (rawChartKey c x (P j) m))| ≤ δ
    rcases lt_or_gt_of_ne (hE s hs i hiL hne) with h | h
    · have a1 := (hsg i hiL hne).2 h
      have a2 := hnj i hiL h
      have a3 : (0 : ℝ) ≤ n / P j := by positivity
      have a4 := (abs_le.1 hcl').2
      linarith
    · have a1 := (hsg i hiL hne).1 h
      have : σ i (keyScales c (P j) (rawChartKey c x (P j) m)) =
          lin c (entry c f (J s) i) (keyScales c (P j) (rawChartKey c x (P j) m)) := by
        simp only [σ]; rw [hJk, ite_eq_left a1]
      rw [this]
      exact hcl'.trans hδj.le

end CriticalFK.P1923
