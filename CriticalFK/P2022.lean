import CriticalFK.P2021Use
import CriticalFK.P2022Side
import CriticalFK.P1925Plan

/-! P2022. **`P1925.Gap9`**: the sum over the hidden data near one typical scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen hiddenMass requests)
open P1893 (Generic Draft Loose SameKind codeAt keyOf)
open H22 (layout markCell hiddenOf hiddenSum)

variable {c : FiniteChartCode}

/-- **ONE CHOICE OF SIDES.** -/
theorem sideSum (hK : OneKind) (hO : OneKey) (hS : SidesOccur) (hC : CellsFixed) (hT : TargetsKnown) (hrel : P1893.Relist) (hmass : P1893.Mass) :
    OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∀ σ, SideSum c bound P ok s σ := by
  intro c hc bound P hP hlim
  obtain ⟨okK, uK, hK⟩ := hK c hc bound P hP hlim
  obtain ⟨okO, uO, hO⟩ := hO c hc bound P hP hlim
  obtain ⟨okS, uS, hS⟩ := hS c hc bound P hP hlim
  obtain ⟨okC, uC, hC⟩ := hC c hc bound P hP hlim
  obtain ⟨f, hT⟩ := hT c hc
  refine ⟨fun j k => okK j k ∧ okO j k ∧ okS j k ∧ okC j k, uK.and (uO.and (uS.and uC)), fun s hs σ => ?_⟩
  obtain ⟨V₁, o₁, m₁, n₁, h₁⟩ := hK s hs
  obtain ⟨V₂, o₂, m₂, n₂, h₂⟩ := hO s hs
  obtain ⟨V₃, o₃, m₃, n₃, h₃⟩ := hS s hs
  have hP0 : ∀ j, 0 < P j := fun j => by linarith [hP j]
  by_cases hex : ∃ j, n₁ ≤ j ∧ n₃ ≤ j ∧ ∃ k, KeyFine c (P j) k ∧ okK j k ∧ okS j k ∧ keyScales c (P j) k ∈ V₁ ∩ V₃ ∧ ∃ m x, Good c bound (P j) k m σ x
  swap
  · refine ⟨V₁ ∩ V₃, fun _ => 0, o₁.inter o₃, ⟨m₁, m₃⟩, continuousOn_const, fun _ _ => le_rfl, fun s' hs' δ hδ =>
      ⟨V₁ ∩ V₃, o₁.inter o₃, hs', max n₁ n₃, fun j hj k hf o v m hm => ?_⟩⟩
    have he : IsEmpty (withSides c (P j) m k σ) := ⟨by
      rintro ⟨z, ⟨x, h1, h2, h3⟩, h4⟩
      obtain ⟨y, h5, h6⟩ := good_of (bound := bound) (hP0 j) hm.1 h1 h2
      have h7 : sides c (P j) m y = σ := by rw [← h4, ← h3, ← h6]; rfl
      rw [h7] at h5
      exact hex ⟨j, (le_max_left _ _).trans hj, (le_max_right _ _).trans hj, k, hf, o.1, o.2.2.1, v, m, y, h5⟩⟩
    rw [tsum_empty]
    simpa using hδ.le
  obtain ⟨j₁, hj₁, hj₃, k₁, f₁, ok₁, ok₃, v₁, mm₁, x₁, hx₁⟩ := hex
  obtain ⟨V₀, n, e, E, R, o₀, m₀, ce, he, hV⟩ := hC s hs σ
  let D : Data c := {
    B := poolBirth x₁, f := f, M := (callers c).toFinset.sup f + 1, q := (callers c).toFinset.sup n, n := n, E := E, R := R
    hB := fun a ha => birth_facts hx₁.draft hx₁.code ha
    hf := fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := f) (List.mem_toFinset.2 (reads_caller ha)))
    hn := fun b hb => Finset.le_sup (f := n) (List.mem_toFinset.2 hb) }
  have ord : ∀ s' ∈ V₀, Ordered D fun b i => e b i s' := fun s' h b => ⟨(he b).1, (he b).2 s' h⟩
  let F : ChartScales → ℝ := fun s' => ∑' w : D.L₀, wordMass (law D fun b i => e b i s') w.1
  have near : ∀ s' ∈ V₀, ∀ ε > 0, ∀ᶠ s'' in 𝓝 s', |F s'' - F s'| ≤ ε := by
    intro s' hs' ε hε
    obtain ⟨δ, hδ, h⟩ := sums_near (ord s' hs') hε
    filter_upwards [law_near o₀ ce ord hs' hδ, o₀.mem_nhds hs'] with s'' h1 h2
    exact (h _ (law_law (ord s'' h2)) h1 _ (.inl rfl)).2
  refine ⟨V₀ ∩ (V₁ ∩ (V₂ ∩ V₃)), F, o₀.inter (o₁.inter (o₂.inter o₃)), ⟨m₀, m₁, m₂, m₃⟩, fun s' hs' => ?_,
    fun s' hs' => tsum_nonneg fun w => mass_nonneg (law_law (ord s' hs'.1)) _, ?_⟩
  · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [near s' hs'.1 (ε / 2) (by positivity)] with s'' h
    rw [Real.dist_eq]; linarith
  rintro s' ⟨q0, q1, q2, q3⟩ δ hδ
  obtain ⟨δ', hδ', hsum⟩ := sums_near (ord s' q0) (half_pos hδ)
  -- the tolerance
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ b : D.Birth, d ≤ e b (n b) s' / 2 ∧ ((D.q + 1) * (8 * d / e b (n b) s') ≤ δ' ∧
      ∀ i < n b, 4 * d ≤ e b (i + 1) s' - e b i s') := by
    have ev : ∀ {g : ℝ → ℝ}, Continuous g → ∀ {y}, g 0 < y → ∀ᶠ d in 𝓝[>] (0:ℝ), g d ≤ y := fun hg _ hy =>
      (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hy)).mono fun _ h => le_of_lt h
    have a1 : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ b : D.Birth, d ≤ e b (n b) s' / 2 ∧ ((D.q + 1) * (8 * d / e b (n b) s') ≤ δ' ∧
        ∀ i < n b, 4 * d ≤ e b (i + 1) s' - e b i s') := by
      refine eventually_all.2 fun b => ?_
      have := end_pos (e := fun i => e b i s') (ord s' q0 b).2.1 (ord s' q0 b).1 (ord s' q0 b).2.2
      exact (ev continuous_id (by simpa using this)).and ((ev (by fun_prop) (by simpa using hδ')).and
        ((Set.finite_lt_nat (n b)).eventually_all.2 fun i hi => ev (by fun_prop) (by
          have h9 := (ord s' q0 b).2.2 i hi
          dsimp only at h9
          simp only [mul_zero]; linarith)))
    obtain ⟨d, b1, b2⟩ := (eventually_mem_nhdsWithin.and a1).exists
    exact ⟨d, b1, b2⟩
  obtain ⟨d, hd0, hd⟩ := hd
  obtain ⟨V₅, o₅, m₅, n₅, h₅⟩ := hV s' q0 d hd0
  obtain ⟨n₆, h₆⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (1 / d))
  obtain ⟨V₇, h₇, o₇, m₇⟩ := mem_nhds_iff.1 (near s' q0 (δ / 2) (half_pos hδ))
  refine ⟨V₅ ∩ (V₇ ∩ (V₁ ∩ (V₂ ∩ V₃))), o₅.inter (o₇.inter (o₁.inter (o₂.inter o₃))), ⟨m₅, m₇, q1, q2, q3⟩, max n₅ (max n₁ (max n₂ (max n₃ n₆))), ?_⟩
  intro j hj k hf o v m hm
  simp only [ge_iff_le, max_le_iff] at hj
  obtain ⟨j5, j1, j2, j3, j6⟩ := hj
  obtain ⟨v5, v7, v1, v2, v3⟩ := v
  have hPd : 1 / P j ≤ d := by
    have := h₆ j j6
    rw [div_le_iff₀ hd0] at this
    rw [div_le_iff₀ (hP0 j)]; linarith
  -- one chart at the marks m
  obtain ⟨σ', z, hz⟩ := cell_good (hP0 j) hm
  obtain ⟨m', x, hx'⟩ := h₃ j₁ hj₃ j j3 k₁ k f₁ ok₃ v₁.2 hf o.2.2.1 v3 σ mm₁ x₁ hx₁
  have hx := (h₂ j j2 k hf o.2.1 v2 σ m' x σ' m z hx' hz).1
  have sees : ∀ y, Good c bound (P j) k m σ y → Sees D (fun b i => e b i s') d (P j) m y := by
    intro y hy
    have hb : ∀ a ∈ callers c, poolBirth y a = D.B a := (h₁ j₁ hj₁ j j1 k₁ k f₁ ok₁ v₁.1 hf o.1 v1 σ mm₁ x₁ m y hx₁ hy).birth
    obtain ⟨g1, g2, g3, g4⟩ := h₅ j j5 k hf o.2.2.2 v5 m y hy
    have hlo : ∀ a, D.Lo a → Loose c y a := fun a ha => ⟨ha.1, by rw [hb a ha.1]; exact ha.2.1, ha.2.2⟩
    have hfit : ∃ τ, Fits c y τ := by
      refine P2021.fits_of_cells (hP0 j) hPd (n := n) (e := fun b i => e b i s') (E := E) (fun b => ((he b).2 s' q0).1)
        (fun a ha i hi => ?_) (fun a ha => ?_) g2 g3
      · have hB := (birth_facts hy.draft hy.code ha.1).1
        have hBB := (birth_facts hy.draft hy.code ha.1).2
        have h9 := (hd ⟨poolBirth y a, hB, (hb _ hB).symm.trans hBB⟩).2.2 i hi
        dsimp only at h9 ⊢
        linarith
      · exact g1 _ (birth_facts hy.draft hy.code ha.1).1 (birth_facts hy.draft hy.code ha.1).2
    refine ⟨hy.draft, hy.code, hb, hT (P j) (hP j) m y hy.draft hy.code hfit, fun a ha v hv i hi => ?_, fun a ha => ?_, fun τ ζ h => ?_⟩
    · have := g2 a ha
      rw [hb a ha] at this
      exact this v hv i hi.1 hi.2.1 hi.2.2
    · have := g3 a (hlo a ha)
      rwa [hb a ha.1] at this
    · refine g4 τ ζ fun a ha => ?_
      have ha' : D.Lo a := ⟨ha.1, by rw [← hb a ha.1]; exact ha.2.1, ha.2.2⟩
      obtain ⟨t1, t2, t3, t4, t5⟩ := h a ha'
      rw [hb a ha.1]
      exact ⟨t1, t3, t2, t4, t5⟩
  have X := sees x hx
  have hrim : ∀ b : D.Birth, |(rimLen x b : ℝ) / P j - e b (n b) s'| ≤ d := fun b =>
    (h₅ j j5 k hf o.2.2.2 v5 m x hx).1 b b.2.1 ((X.birth b b.2.1).trans b.2.2)
  have hpos : ∀ b : D.Birth, 0 < rimLen x b := by
    intro b
    have h1 := (abs_le.1 (hrim b)).1
    have h2 := (hd b).1
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at h1
    linarith
  obtain ⟨s1, s2⟩ := X.squeeze hrel hmass hc (hP j) hd0.le (fun b _ => (ord s' q0 b).2.2) hx.key hx.side fun y y1 y2 y3 y4 => by
    have hy : Good c bound (P j) k m σ y := ⟨hx.marks, y1, y2, y3, y4⟩
    have := (h₂ j j2 k hf o.2.1 v2 σ m x σ m y hx hy).2.2 rfl
    exact ⟨sees y hy, this⟩
  rw [Sees.listSum_eq hpos] at s1 s2
  set p : D.Birth → Option (Fin D.q) → ℝ := fun b a => freq (rimLen x b) (letter D.q (D.n b) (fun i => e b i s') (P j) d) a with hp
  have pl : IsLaw p := fun b => freq_law (hpos b) _
  have pn : ∀ b a, |p b a - law D (fun b i => e b i s') b a| ≤ δ' := fun b a =>
    (freq_near (D.hn b b.2.1) (ord s' q0 b).2.1 (ord s' q0 b).1 (ord s' q0 b).2.2 (hP0 j) hd0 hPd (hd b).1 (hrim b) a).trans (hd b).2.1
  have t1 := hsum p pl pn _ (.inl rfl)
  have t2 := hsum p pl pn _ (.inr rfl)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => mass_nonneg pl _) t1.1] at s1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => mass_nonneg pl _) t2.1] at s2
  obtain ⟨r1, r2⟩ := between (F := F s') (tsum_nonneg fun w => mass_nonneg pl _) s1 s2 t1.2 t2.2
  refine ⟨r1, ?_⟩
  have r0 : |F (keyScales c (P j) k) - F s'| ≤ δ / 2 := h₇ v7
  have r3 := abs_le.1 r0
  have r2 := abs_le.1 r2
  exact abs_le.2 ⟨by linarith [r2.1, r3.2], by linarith [r2.2, r3.1]⟩

/-- The sum over the hidden data is a finite sum over the sides. -/
theorem hiddenSum_eq (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (S : Finset (List (List F14.Side)))
    (hS : ∀ σ : List (List F14.Side), σ.length = (requests c).length → (∀ l ∈ σ, l.length ≤ 1) → σ ∈ S) :
    hiddenSum c P m k = ∑ σ ∈ S, ∑' z : withSides c P m k σ, hiddenMass c z := by
  unfold hiddenSum
  rw [tsum_subtype (hiddenOf c P m k) (hiddenMass c)]
  simp_rw [fun σ => tsum_subtype (withSides c P m k σ) (hiddenMass c)]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ hiddenOf c P m k
  · have h1 : z.1.map Prod.fst ∈ S := by
      obtain ⟨x, -, -, rfl⟩ := hz
      exact hS _ (by simp [H22.hidden, layout, P1751.piecesOf, finiteMosaicPieces, requests]) (P1893.side_small P m x)
    rw [indicator_of_mem hz, Finset.sum_eq_single_of_mem _ h1 fun σ _ hσ => indicator_of_notMem (fun h => hσ h.2.symm) _,
      indicator_of_mem (show z ∈ withSides c P m k _ from ⟨hz, rfl⟩)]
  · rw [indicator_of_notMem hz]
    exact (Finset.sum_eq_zero fun σ _ => indicator_of_notMem (fun h => hz h.1) _).symm

/-- **THE SUM NEAR ONE TYPICAL SCALE.** -/
theorem Gap9_of : CriticalFK.P1925.Gap9 := by
  intro hK hO hS hC hT hrel hmass c hc bound P hP hlim
  obtain ⟨ok, h1, h2⟩ := sideSum hK hO hS hC hT hrel hmass c hc bound P hP hlim
  refine ⟨ok, h1, fun s hs => ?_⟩
  have hfin := P1893.finite_lists (List.finite_length_le F14.Side 1) (requests c).length
  let S := hfin.toFinset
  choose V F v1 v2 v3 v4 v5 using h2 s hs
  refine ⟨⋂ σ : S, V σ, fun s' => ∑ σ ∈ S, F σ s', isOpen_iInter_of_finite fun σ => v1 _, mem_iInter.2 fun σ => v2 _,
    continuousOn_finsetSum _ fun σ hσ => (v3 σ).mono (iInter_subset (fun σ : S => V σ) ⟨σ, hσ⟩),
    fun s' hs' => Finset.sum_nonneg fun σ hσ => v4 σ s' (mem_iInter.1 hs' ⟨σ, hσ⟩), fun s' hs' δ hδ => ?_⟩
  have h3 := NearAt.all fun σ : S => v5 σ s' (mem_iInter.1 hs' σ) (δ / (S.card + 1)) (by positivity)
  refine h3.mono (fun _ _ h => h) fun j k h m hm => ?_
  rw [hiddenSum_eq (P j) m k S fun σ a b => hfin.mem_toFinset.2 ⟨a, b⟩]
  have h4 : ∀ σ ∈ S, ∑' z : withSides c (P j) m k σ, hiddenMass c z ≠ ∞ ∧
      |(∑' z : withSides c (P j) m k σ, hiddenMass c z).toReal - F σ (keyScales c (P j) k)| ≤ δ / (S.card + 1) := fun σ hσ => h ⟨σ, hσ⟩ m hm
  refine ⟨ENNReal.sum_ne_top.2 fun σ hσ => (h4 σ hσ).1, ?_⟩
  rw [ENNReal.toReal_sum fun σ hσ => (h4 σ hσ).1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ hσ => (h4 σ hσ).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end CriticalFK.P2022
#print axioms CriticalFK.P2022.Gap9_of
