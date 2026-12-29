import CriticalFK.P1598Caller

/-! P1598: the mass of a code is at most a constant, times 1/P for the ring, 1/P for each mark, times the weight
of its coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

theorem blue_pos (hK : 1 ≤ K) (hP : 0 < P) (G : Good c K P m x) : 0 < palmBlue x := by
  have h := (G.tube.1 (palmBlue x) (by simp)).1
  have : (0:ℝ) < palmBlue x := lt_of_lt_of_le (by positivity) h
  exact_mod_cast this

theorem share_blue (hK : 1 ≤ K) (hP : 0 < P) (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) : palmBlue x = palmBlue y := by
  obtain ⟨j, hj, -⟩ := (central_ring hx.1).2.2 0 (blue_pos hK hP hx.1)
  obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hj).2
  have h1 := (share_ring (cls_key hx hy) (cls_places hx hy) hx.1.real hy.1.real j).2.2
  rwa [ring_central ⟨t, u, by rw [sl_request, h]⟩, ring_central ⟨t, u, by rw [sl_request, h]⟩, central_length, central_length] at h1

/-- Weight of the ring word. -/
def rho (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (S : Set PalmSample) (r : List ℕ) : ℝ≥0∞ :=
  if r.length = palmBlue x ∧ ∀ j ∈ ringCentral c, cut r (sl c x P m j).outerStart (sl c x P m j).outerStop ∈ Sli c P m S j
    then geo r else 0

theorem rho_value (hK : 1 ≤ K) (hP : 0 < P) (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) :
    rho c x P m (Cls c K P m k s κ) (centralRuns y) = geo (centralRuns y) := by
  unfold rho
  rw [ite_eq_left]
  refine ⟨by rw [central_length, share_blue hK hP hx hy], fun j hj => ⟨y, hy, ?_⟩⟩
  obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hj).2
  obtain ⟨h1, h2, -⟩ := share_ring (cls_key hx hy) (cls_places hx hy) hx.1.real hy.1.real j
  rw [(slice_runs hy.1.real.1 j).1, h1, h2, ring_central ⟨t, u, by rw [sl_request, h]⟩]

theorem rho_sum (hK : 1 ≤ K) (hP : 0 < P) (hx : x ∈ Cls c K P m k s κ) :
    ∑' r, rho c x P m (Cls c K P m k s κ) r ≤ ∏ j ∈ ringCentral c, cv c x K P m j := by
  obtain ⟨h1, h2, h3⟩ := central_ring hx.1
  exact ring_cost hK hP hx (ringCentral c) (palmBlue x) h1 h2 h3

theorem ring_mass (hK : 1 ≤ K) (hP : 0 < P) (G : Good c K P m y) :
    ringMass P (centralRuns y) ≤ ENNReal.ofReal (K * P⁻¹) * geo (centralRuns y) := by
  have h1 : perimeterDensity P (centralRuns y).length ≤ P⁻¹ := by
    refine (P659.density_bound hP _).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by simp) hP.le
  have h2 : ((centralRuns y).headD 0 : ℝ) + 1 ≤ K := by
    have hb := blue_pos hK hP G
    have h3 : (centralRuns y).headD 0 = centralHead y - 1 := by
      unfold centralRuns centralHead
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [hn, List.range_succ_eq_map]; rfl
    have h4 : (centralHead y : ℝ) ≤ K := G.tube.2.2.2.2.2.1
    rw [h3]
    rcases Nat.eq_zero_or_pos (centralHead y) with h | h
    · simpa [h] using hK
    · rw [Nat.cast_sub h]; simpa using h4
  have h5 : (((centralRuns y).headD 0 : ℕ) + 1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [show (((centralRuns y).headD 0 : ℕ) + 1 : ℝ≥0∞) = ENNReal.ofReal (((centralRuns y).headD 0 : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp]
    exact ENNReal.ofReal_le_ofReal h2
  unfold ringMass
  rw [mul_comm K, ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- Every used rim is long. -/
theorem rim_large (G : Good c K P m y) {b : BirthMark} (hb : b ∈ c.key.marks) {d} (hd : mosaicCaller y b.1 = some d) :
    P / K ≤ (d.originalRim.length : ℝ) :=
  (G.tube.1 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨b, hb, by rw [hd]; rfl⟩)))).1

theorem inv_small {n : ℕ} (hK : 1 ≤ K) (hP : 0 < P) (h : P / K ≤ (n : ℝ)) : (n : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (K / P) := by
  have hn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h

/-- Used factors. -/
def srcB (c : FiniteChartCode) (a : S12.Address) : Prop := (a, 0) ∈ c.key.marks
def tgtB (c : FiniteChartCode) (y : PalmSample) (a : S12.Address) : Prop := readsTarget c a ∧ (targetPoolIndex y a).isSome

theorem mark_factors (hK : 1 ≤ K) (hP : 0 < P) (G : Good c K P m y) {a : S12.Address} (ha : a ∈ callers c) {d}
    (hd : mosaicCaller y a = some d) (L : ℕ) (E : List ℕ) :
    srcW (codeOf y.2.1 d L E (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) ≤ (if srcB c a then ENNReal.ofReal (K / P) else 1) ∧
    tgtW (codeOf y.2.1 d L E (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) ≤ (if tgtB c y a then ENNReal.ofReal (K / P) else 1) := by
  constructor
  · unfold srcW srcB
    by_cases h : (a, 0) ∈ c.key.marks
    · obtain ⟨-, D, e, h1⟩ := source_fresh G h
      rw [hd] at h1
      have h1 := Option.some.inj h1
      have h2 := rim_large G h hd
      have h3 : d.originalRim.length = d.disk.filling.1 := by rw [h1, rim_length]; rfl
      rw [h3] at h2
      have h4 : d.fresh = true := by rw [h1]; rfl
      simp only [codeOf, h, h4, decide_true, and_self, ite_true, Option.isSome_some]
      exact inv_small hK hP h2
    · simp [codeOf, h]
  · unfold tgtW tgtB
    by_cases h : readsTarget c a
    · cases h1 : targetPoolIndex y a with
      | none => simp [codeOf, index_eq hd, h1]
      | some j =>
        have h2 := read_mark G.real h h1
        obtain ⟨-, D, e, h3, -, h5⟩ := birth_data G.real ha hd
        have h6 := rim_large G h2 h3
        rw [← h5] at h6
        simp only [codeOf, h, decide_true, ite_true, index_eq hd, h1, Option.map_some, Option.getD_some, Option.isSome_some, and_self]
        exact inv_small hK hP h6
    · simp [codeOf, h]

/-- There are at least as many used factors as marks. -/
theorem marks_used (G : Good c K P m y) : c.key.marks.length ≤
    (Finset.univ.filter fun i : Fin (cn c) => srcB c (ad c i)).card + (Finset.univ.filter fun i : Fin (cn c) => tgtB c y (ad c i)).card := by
  have hn : c.key.marks.Nodup := by rw [marks_eq G.real]; exact List.nodup_dedup _
  let f : Fin (cn c) ⊕ Fin (cn c) → BirthMark := fun q => match q with
    | .inl i => (ad c i, 0)
    | .inr i => (poolBirth y (ad c i), (targetPoolIndex y (ad c i)).elim 0 (· + 1))
  have hsub : c.key.marks.toFinset ⊆ ((Finset.univ.filter fun i : Fin (cn c) => srcB c (ad c i)).disjSum
      (Finset.univ.filter fun i : Fin (cn c) => tgtB c y (ad c i))).image f := by
    intro b hb
    rw [List.mem_toFinset] at hb
    obtain ⟨a, ha, hr, h1, h2⟩ := mark_source G.real hb
    rw [Finset.mem_image]
    rcases h2 with h2 | ⟨j, h2, h3⟩
    · have hb' : (b.1, 0) ∈ c.key.marks := by rw [← h2]; exact hb
      obtain ⟨n, hn, he⟩ := List.getElem_of_mem (source_fresh G hb').1
      have he' : ad c ⟨n, hn⟩ = b.1 := he
      refine ⟨.inl ⟨n, hn⟩, ?_, ?_⟩
      · rw [Finset.inl_mem_disjSum, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [he']; exact hb'⟩
      · exact Prod.ext he' h2.symm
    · obtain ⟨n, hn, he⟩ := List.getElem_of_mem ha
      have he' : ad c ⟨n, hn⟩ = a := he
      refine ⟨.inr ⟨n, hn⟩, ?_, ?_⟩
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [he']; exact ⟨hr, by rw [h2]; rfl⟩⟩
      · refine Prod.ext ?_ ?_
        · change poolBirth y (ad c ⟨n, hn⟩) = b.1; rw [he', h1]
        · change (targetPoolIndex y (ad c ⟨n, hn⟩)).elim 0 (· + 1) = b.2; rw [he', h2, h3]; rfl
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [List.toFinset_card_of_nodup hn, Finset.card_disjSum] at this

/-- **The mass of a code.** -/
theorem mass_le {h : ℕ → ℝ} {C C₃ : ℝ} (hK : 1 ≤ K) (hP : 0 < P) (hKP : K ≤ P) (H : Pot h C C₃ K P) (hx : x ∈ Cls c K P m k s κ)
    (hy : y ∈ Cls c K P m k s κ) : chartMass P (chartCode c y P m) ≤
      ENNReal.ofReal (K * P⁻¹) * ENNReal.ofReal (K / P) ^ c.key.marks.length * ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) ^ cn c *
        totalWeight (LL c x P m) (WW c x P m h (Cls c K P m k s κ)) (GG c x P m) (szOf c x) (rho c x P m (Cls c K P m k s κ))
          (Phi c P m y) := by
  have hf : ENNReal.ofReal (K / P) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, div_le_one hP]; exact hKP
  have h1 : (((chartCode c y P m).2.map fun q => (q.map callerMass).getD 1).prod) ≤
      ∏ i : Fin (cn c), ((if srcB c (ad c i) then ENNReal.ofReal (K / P) else 1) * (if tgtB c y (ad c i) then ENNReal.ofReal (K / P) else 1) *
        (ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) * coordWeight (LL c x P m) (WW c x P m h (Cls c K P m k s κ)) (GG c x P m) i
          (perim y (ad c i) 0) (coordOf c y P m (ad c i)))) := by
    unfold chartCode
    dsimp only
    rw [List.map_map, ← fin_prod_eq]
    refine Finset.prod_le_prod fun i _ => ?_
    obtain ⟨d, hd⟩ := hy.1.caller (ad_mem i)
    have hd' : mosaicCaller y (callers c)[i] = some d := hd
    simp only [Function.comp_apply, hd', Option.map_some, Option.getD_some]
    refine (caller_bound H hx hy i hd _ _).trans ?_
    obtain ⟨h2, h3⟩ := mark_factors hK hP hy.1 (ad_mem i) hd (stopStep c y P m (ad c i)) (entered c y (ad c i))
    gcongr
  have h2 : ∏ i : Fin (cn c), ((if srcB c (ad c i) then ENNReal.ofReal (K / P) else 1) * (if tgtB c y (ad c i) then ENNReal.ofReal (K / P) else 1)) ≤
      ENNReal.ofReal (K / P) ^ c.key.marks.length := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
      Finset.prod_const, Finset.prod_const, ← pow_add]
    exact pow_le_pow_right_of_le_one' hf (marks_used hy.1)
  unfold chartMass totalWeight
  have h3 : ∀ i, szOf c x (Phi c P m y).1 (Phi c P m y).2 i = perim y (ad c i) 0 := size_eq hx hy
  simp only [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.prod_mul_distrib] at h2
  have h4 := ring_mass hK hP hy.1
  rw [← rho_value hK hP hx hy] at h4
  calc _ ≤ (ENNReal.ofReal (K * P⁻¹) * rho c x P m (Cls c K P m k s κ) (centralRuns y)) *
        (ENNReal.ofReal (K / P) ^ c.key.marks.length * (ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) ^ cn c *
          ∏ i, coordWeight (LL c x P m) (WW c x P m h (Cls c K P m k s κ)) (GG c x P m) i
          (perim y (ad c i) 0) (coordOf c y P m (ad c i)))) := mul_le_mul' h4 (h1.trans (by gcongr))
    _ = _ := by simp only [Phi]; ring

end CriticalFK.P1598
