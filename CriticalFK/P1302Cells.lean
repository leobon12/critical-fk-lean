import CriticalFK.P1302Main
import CriticalFK.P551Marks

/-! P1302: the mark cell. At prescribed places of the cuts every cut of a clock prescribes
`⌊peelingTime P * u⌋` and every cut of a ring `⌊length * u⌋`, and different cuts read different
coordinates of the seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

/-- The neutral mark at which a cutting request ends. -/
def endMark : MosaicRequest → Option (ℚ × ℚ × ℕ)
  | .sweep _ _ (.mark lo hi k) | .chunk _ _ _ (.mark lo hi k) | .central _ (.mark lo hi k) =>
      some (lo,hi,k)
  | _ => none

/-- Order of the length of the axis which is cut. -/
def cutWeight (P : ℝ) : MosaicRequest → ℝ
  | .sweep _ _ (.mark _ _ _) => F05.peelingTime P
  | .chunk _ _ _ (.mark _ _ _) | .central _ (.mark _ _ _) => P
  | _ => 1

/-- Length of the axis, from the place. -/
def cutLength (P : ℝ) (a : MosaicRequest) (n : ℕ) : ℝ :=
  match a with | .sweep _ _ _ => F05.peelingTime P | _ => n

theorem seeds_box {I : Type} [Fintype I] (key : I → SeedKey) (h : Function.Injective key)
    (J : I → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) :
    seedsLaw {u | ∀ i, u (key i) ∈ J i} = ∏ i, seedLaw (J i) := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SeedKey => seedLaw) h
  rw [Measure.infinitePi_eq_pi (μ := fun _ : I => seedLaw)] at h1
  rw [← Measure.pi_pi, ← h1, Measure.map_apply (by fun_prop) (.univ_pi hJ)]
  simp [seedsLaw, preimage, Set.mem_pi]

/-- One rounded uniform variable. -/
theorem floor_cell {L lo hi : ℝ} (hL : 0 < L) (h : lo < hi) (n : ℕ) :
    seedLaw {u | (n:ℝ) ≤ L * (lo + (hi-lo)*u) ∧ L * (lo + (hi-lo)*u) < n+1} ≤
      ENNReal.ofReal (1 / (L*(hi-lo))) := by
  have hd : 0 < hi - lo := sub_pos.2 h
  refine (Measure.restrict_apply_le _ _).trans ?_
  refine (measure_mono (t := Ico ((n/L-lo)/(hi-lo)) (((n+1)/L-lo)/(hi-lo))) ?_).trans ?_
  · rintro u ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hd, sub_le_iff_le_add, div_le_iff₀ hL]; linarith
    · rw [lt_div_iff₀ hd, lt_sub_iff_add_lt, lt_div_iff₀ hL]; linarith
  · rw [Real.volume_Ico]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring

variable {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}

theorem piece_at {h i : ℕ} {a : MosaicRequest} (ha : (mosaicRequests h)[i]? = some a) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i a) := by
  simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, ha]

/-- One cut prescribes one rounded uniform variable. -/
theorem cut_fact (hx : c.Realized x P m) (hb : InBounds c K P x m) (hK : 1 ≤ K) (hP : 1 < P)
    {i : ℕ} {a : MosaicRequest} (ha : (mosaicRequests c.key.requests)[i]? = some a)
    {lo hi : ℚ} {k : ℕ} (he : endMark a = some (lo,hi,k)) :
    ∃ z, (places c x P m)[i]? = some z ∧ cutWeight P a / K ≤ cutLength P a z.2 ∧ lo < hi ∧
      (z.1:ℝ) ≤ cutLength P a z.2 * (lo + ((hi:ℝ)-lo) * m.1 (4,[],k)) ∧
      cutLength P a z.2 * (lo + ((hi:ℝ)-lo) * m.1 (4,[],k)) < z.1 + 1 := by
  have hp := piece_at (x := x) (P := P) (m := m) ha
  have hmem := List.mem_of_getElem? hp
  have hv := hx.1.2.1 _ hmem
  have hT := peelingTime_pos hP
  have hz : (places c x P m)[i]? =
      some (place (readMosaicPiece x P (mosaicRequests c.key.requests) m i a)) := by
    rw [places, List.getElem?_map, hp]; rfl
  have hfl : ∀ L : ℝ, 0 ≤ L → (MosaicTime.mark lo hi k).Interior m →
      ((⌊L * mosaicTime m (.mark lo hi k)⌋₊ : ℕ) : ℝ) ≤ L * (lo + ((hi:ℝ)-lo) * m.1 (4,[],k)) ∧
      L * (lo + ((hi:ℝ)-lo) * m.1 (4,[],k)) < (⌊L * mosaicTime m (.mark lo hi k)⌋₊ : ℕ) + 1 := by
    intro L hL hI
    have h0 : 0 ≤ mosaicTime m (.mark lo hi k) := hI.1.trans hI.2.2.1.le
    exact ⟨Nat.floor_le (mul_nonneg hL h0), Nat.lt_floor_add_one _⟩
  refine ⟨_, hz, ?_⟩
  cases a with
  | sweep b t u =>
    cases u with
    | mark lo' hi' k' =>
      cases he
      have hI : (MosaicTime.mark lo hi k).Interior m := hv.2.2.2.2.1.1
      exact ⟨div_le_self hT.le hK, hI.2.1, hfl _ hT.le hI⟩
    | _ => cases he
  | chunk b ε t u =>
    cases u with
    | mark lo' hi' k' =>
      cases he
      rcases hj : mosaicJump x b P ε true (m.2[i]?.getD 0) with _ | ⟨j, e⟩
      · exfalso
        have := hv.2.1
        simp [readMosaicPiece, MosaicRequest.address, hj] at this
      · obtain ⟨-, -, -, hv⟩ := hv
        rw [P562.readMosaicPiece_request] at hv
        obtain ⟨-, -, hI, -, -, -, -, -, -, e', he', side, runs, hs, -⟩ :
            0 < ε ∧ t.Interior m ∧ (MosaicTime.mark lo hi k).Interior m ∧ _ := hv
        have hev : (readMosaicPiece x P (mosaicRequests c.key.requests) m i
            (.chunk b ε t (.mark lo hi k))).events = [e] := by
          simp [readMosaicPiece, MosaicRequest.address, hj]
        rw [hev, List.mem_singleton] at he'
        subst he'
        have h2 : place (readMosaicPiece x P (mosaicRequests c.key.requests) m i
            (.chunk b ε t (.mark lo hi k))) =
            (⌊(runs.length:ℝ) * mosaicTime m (.mark lo hi k)⌋₊, runs.length) := by
          simp [place, readMosaicPiece, MosaicRequest.address, hj, hs]
        rw [h2]
        refine ⟨?_, hI.2.1, hfl _ (Nat.cast_nonneg _) hI⟩
        refine (hb.1 runs.length ?_).1
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hmem, ?_⟩))
        have hr : (readMosaicPiece x P (mosaicRequests c.key.requests) m i
            (.chunk b ε t (.mark lo hi k))).request.isJump = true := by
          rw [P562.readMosaicPiece_request]; rfl
        unfold pieceSizes
        rw [hr, hev]
        simp [hs]
    | _ => cases he
  | central t u =>
    cases u with
    | mark lo' hi' k' =>
      cases he
      have hI : (MosaicTime.mark lo hi k).Interior m := hv.2.2.2.2.1
      refine ⟨?_, hI.2.1, hfl _ (Nat.cast_nonneg _) hI⟩
      exact (hb.1 (palmBlue x) (by simp)).1
    | _ => cases he
  | _ => cases he

theorem endMark_mem {a : MosaicRequest} {lo hi : ℚ} {k : ℕ} (h : endMark a = some (lo,hi,k)) :
    MosaicTime.mark lo hi k ∈ times a := by
  cases a with
  | sweep b t u => cases u <;> cases h; simp [times]
  | chunk b ε t u => cases u <;> cases h; simp [times]
  | central t u => cases u <;> cases h; simp [times]
  | _ => cases h

/-- Different cuts end at different marks. -/
theorem cut_inj (hx : c.Realized x P m) (hs : MarksSeparate (mosaicRequests c.key.requests) m)
    {i j : ℕ} (hij : i < j) {a b : MosaicRequest}
    (ha : (mosaicRequests c.key.requests)[i]? = some a)
    (hb : (mosaicRequests c.key.requests)[j]? = some b) {lo hi lo' hi' : ℚ} {k k' : ℕ}
    (ea : endMark a = some (lo,hi,k)) (eb : endMark b = some (lo',hi',k')) : k ≠ k' := by
  rintro rfl
  obtain ⟨rfl, rfl, hax⟩ := hs i j a b ha hb _ _ _ _ k (endMark_mem ea) (endMark_mem eb)
  have hp := piece_at (x := x) (P := P) (m := m) ha
  have hq := piece_at (x := x) (P := P) (m := m) hb
  have hvp := (hx.1.2.1 _ (List.mem_of_getElem? hp)).2.2.2
  have hvq := (hx.1.2.1 _ (List.mem_of_getElem? hq)).2.2.2
  obtain ⟨hi', hp'⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨hj', hq'⟩ := List.getElem?_eq_some_iff.1 hq
  have hsep := List.pairwise_iff_getElem.1 hx.1.2.2.1 i j hi' hj' hij
  rw [hp', hq'] at hsep
  rw [P562.readMosaicPiece_request] at hvp hvq
  unfold MosaicPiece.Separate at hsep
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at hsep
  cases a with
  | sweep a₁ t u =>
    cases u with
    | mark =>
      cases ea
      cases b with
      | sweep b₁ t' u' =>
        cases u' with
        | mark =>
          cases eb
          simp only [markAxis, Prod.mk.injEq, true_and, and_true] at hax
          subst hax
          have h1 := hvp.2.2.1
          have h2 := hvq.2.2.1
          have h3 := hsep rfl
          simp only [readMosaicPiece, MosaicRequest.address, MosaicRequest.isJump,
            Bool.false_eq_true, false_and, or_false] at h1 h2 h3
          omega
        | _ => cases eb
      | chunk b₁ ε t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | central t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | _ => cases eb
    | _ => cases ea
  | chunk a₁ ε t u =>
    cases u with
    | mark =>
      cases ea
      cases b with
      | chunk b₁ ε' t' u' =>
        cases u' with
        | mark =>
          cases eb
          simp only [markAxis, Prod.mk.injEq, true_and] at hax
          obtain ⟨rfl, rfl, hr⟩ := hax
          rcases hj : mosaicJump x a₁ P ε true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
          · have := (hx.1.2.1 _ (List.mem_of_getElem? hp)).2.1
            simp [readMosaicPiece, MosaicRequest.address, hj] at this
          · have hj2 := hj
            rw [hr] at hj2
            have h1 := hvp.2.2.2.2.2.2.2.1
            have h2 := hvq.2.2.2.2.2.2.2.1
            have h3 := hsep rfl
            simp only [readMosaicPiece, MosaicRequest.address, MosaicRequest.isJump, hj, hj2,
              true_and] at h1 h2 h3
            omega
        | _ => cases eb
      | sweep b₁ t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | central t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | _ => cases eb
    | _ => cases ea
  | central t u =>
    cases u with
    | mark =>
      cases ea
      cases b with
      | central t' u' =>
        cases u' with
        | mark =>
          cases eb
          have h1 := hvp.2.2.2.2.2.2.1
          have h2 := hvq.2.2.2.2.2.2.1
          simp only [readMosaicPiece] at h1 h2 hsep
          omega
        | _ => cases eb
      | sweep b₁ t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | chunk b₁ ε t' u' => cases u' <;> cases eb; simp [markAxis] at hax
      | _ => cases eb
    | _ => cases ea
  | _ => cases ea

theorem cutWeight_pos {P : ℝ} (hP : 1 < P) (a : MosaicRequest) : 0 < cutWeight P a := by
  have := peelingTime_pos hP
  have : 0 < P := by linarith
  unfold cutWeight
  split <;> first | assumption | positivity

theorem cutWeight_one {P : ℝ} {a : MosaicRequest} (h : endMark a = none) : cutWeight P a = 1 := by
  cases a with
  | sweep b t u => cases u <;> first | rfl | cases h
  | chunk b ε t u => cases u <;> first | rfl | cases h
  | central t u => cases u <;> first | rfl | cases h
  | _ => rfl

theorem markUnit_eq (c : FiniteChartCode) (P : ℝ) :
    F05.peelingTime P ^ clockMarks c * P ^ ringMarks c =
      ((mosaicRequests c.key.requests).map (cutWeight P)).prod := by
  unfold clockMarks ringMarks
  induction mosaicRequests c.key.requests with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    cases a with
    | sweep b t u => cases u <;> simp [cutWeight, pow_succ]; ring
    | chunk b ε t u => cases u <;> simp [cutWeight, pow_succ]; ring
    | central t u => cases u <;> simp [cutWeight, pow_succ]; ring
    | _ => simp [cutWeight]

/-- MARK CELLS: at prescribed places the marks have mass at most a constant times
`1/(peelingTime P ^ clockMarks * P ^ ringMarks)`. -/
theorem markCell_le (c : FiniteChartCode) (bound : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ P : ℝ, 1 < P → ∀ s, mosaicMarkLaw (markCell c bound K P s) ≤
      C * (ENNReal.ofReal (F05.peelingTime P ^ clockMarks c * P ^ ringMarks c))⁻¹ := by
  set q := mosaicRequests c.key.requests with hq
  let I := {i : Fin q.length // (endMark q[i]).isSome}
  let e : I → ℚ × ℚ × ℕ := fun i => (endMark q[i.1]).get i.2
  have he : ∀ i : I, endMark q[i.1] = some ((e i).1, (e i).2.1, (e i).2.2) :=
    fun i => (Option.some_get i.2).symm
  let N : ℝ≥0∞ := Measure.count (P551.rankBox q.length bound)
  have hN : N ≠ ∞ := (Measure.count_apply_lt_top.2 (P551.rankBox_finite _ _)).ne
  refine ⟨(∏ i : I, ENNReal.ofReal (K / ((e i).2.1 - (e i).1))) * N,
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) hN,
    fun P hP s => ?_⟩
  by_cases hne : (markCell c bound K P s) = ∅
  · rw [hne, measure_empty]; exact zero_le
  obtain ⟨m₀, -, hs, x₀, hx₀, hb₀, hp₀⟩ := nonempty_iff_ne_empty.2 hne
  have hget : ∀ i : I, q[i.1.val]? = some q[i.1] := fun i => List.getElem?_eq_getElem i.1.isLt
  let key : I → SeedKey := fun i => (4,[],(e i).2.2)
  have hkey : Function.Injective key := by
    intro i j h
    have h' : (e i).2.2 = (e j).2.2 := by simpa [key] using h
    by_contra hn
    have hv : i.1.val ≠ j.1.val := fun h => hn (Subtype.ext (Fin.ext h))
    rcases lt_or_gt_of_ne hv with hl | hl
    · exact cut_inj hx₀ hs hl (hget i) (hget j) (he i) (he j) h'
    · exact cut_inj hx₀ hs hl (hget j) (hget i) (he j) (he i) h'.symm
  let z : I → ℕ × ℕ := fun i => (s[i.1.val]?).getD (0,0)
  let L : I → ℝ := fun i => cutLength P q[i.1] (z i).2
  let J : I → Set ℝ := fun i => {u | ((z i).1:ℝ) ≤ L i * ((e i).1 + (((e i).2.1:ℝ)-(e i).1)*u) ∧
    L i * ((e i).1 + (((e i).2.1:ℝ)-(e i).1)*u) < (z i).1 + 1}
  have hJ : ∀ i, MeasurableSet (J i) := fun i => by
    have h : Measurable fun u : ℝ => L i * ((e i).1 + (((e i).2.1:ℝ)-(e i).1)*u) := by fun_prop
    exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
  have hfact : ∀ i, cutWeight P q[i.1] / K ≤ L i ∧ (e i).1 < (e i).2.1 := by
    intro i
    obtain ⟨y, hy, h1, h2, -⟩ := cut_fact hx₀ hb₀ hK hP (hget i) (he i)
    rw [hp₀] at hy
    refine ⟨?_, h2⟩
    change _ ≤ cutLength P q[i.1] ((s[i.1.val]?).getD (0,0)).2
    rw [hy]; exact h1
  have hsub : markCell c bound K P s ⊆
      {u | ∀ i, u (key i) ∈ J i} ×ˢ P551.rankBox q.length bound := by
    rintro m ⟨hm, -, x, hx, hb, hp⟩
    refine ⟨fun i => ?_, hm.1.1, hm.2⟩
    obtain ⟨y, hy, -, -, h3, h4⟩ := cut_fact hx hb hK hP (hget i) (he i)
    rw [hp] at hy
    have hz : z i = y := by change (s[i.1.val]?).getD (0,0) = y; rw [hy]; rfl
    exact ⟨by change ((z i).1:ℝ) ≤ cutLength P q[i.1] (z i).2 * _; rw [hz]; exact h3,
      by change cutLength P q[i.1] (z i).2 * _ < ((z i).1:ℝ) + 1; rw [hz]; exact h4⟩
  have hK0 : 0 < K := by linarith
  have hcell : ∀ i, seedLaw (J i) ≤ ENNReal.ofReal (K / ((e i).2.1 - (e i).1)) *
      ENNReal.ofReal (cutWeight P q[i.1])⁻¹ := by
    intro i
    obtain ⟨h1, h2⟩ := hfact i
    have hw := cutWeight_pos hP q[i.1]
    have hL : 0 < L i := lt_of_lt_of_le (by positivity) h1
    have h2' : ((e i).1:ℝ) < (e i).2.1 := by exact_mod_cast h2
    have hd : (0:ℝ) < (e i).2.1 - (e i).1 := sub_pos.2 h2'
    refine (floor_cell hL h2' _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hd, one_mul]
    have h3 : 1 ≤ K * (cutWeight P q[i.1])⁻¹ * L i := by
      rw [div_le_iff₀ hK0] at h1
      rw [mul_assoc, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ hw]
      linarith
    nlinarith
  have hprod : ∏ i : I, cutWeight P q[i.1] =
      F05.peelingTime P ^ clockMarks c * P ^ ringMarks c := by
    rw [markUnit_eq]
    refine Eq.trans ?_ (Fin.prod_univ_fun_getElem q (cutWeight P))
    refine (Finset.prod_subtype (Finset.univ.filter fun i : Fin q.length =>
      (endMark q[i]).isSome) (by simp) (fun i => cutWeight P q[i])).symm.trans ?_
    refine Finset.prod_filter_of_ne fun i _ hi => ?_
    by_contra hn
    exact hi (cutWeight_one (by simpa using hn))
  calc _ ≤ _ := measure_mono hsub
    _ = (∏ i, seedLaw (J i)) * N := by
        have := P551.seeds_probability
        rw [mosaicMarkLaw, Measure.prod_prod, seeds_box key hkey J hJ]
    _ ≤ (∏ i : I, ENNReal.ofReal (K / ((e i).2.1 - (e i).1)) *
          ENNReal.ofReal (cutWeight P q[i.1])⁻¹) * N := by
        gcongr with i
        exact hcell i
    _ = _ := by
        have hpos : 0 < ∏ i : I, cutWeight P q[i.1] :=
          Finset.prod_pos fun i _ => cutWeight_pos hP _
        rw [Finset.prod_mul_distrib, ← hprod, ← ENNReal.ofReal_inv_of_pos hpos,
          ← ENNReal.ofReal_prod_of_nonneg fun i _ => (inv_pos.2 (cutWeight_pos hP _)).le,
          Finset.prod_inv_distrib]
        ring

end CriticalFK.P1302
