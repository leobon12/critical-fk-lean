import CriticalFK.P1257Close
import CriticalFK.P1258Descent

/-! `P508.Gap6`: the time modulus of the balanced trunks on the sphere in the bounded bands (p. 178),
by the argument of P1257 for the diameters, read at one late level. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1258
open I01 S19 F14 P1257

/-- Some trunk of a band `k ≤ K`, reached before a crossing of `P`, with incidence costs at most `L`, has
two points within the time `T exp(-N)` at a distance larger than `ε scale(P)`. -/
def SlowCode (G : Geometry) (ε L P : ℝ) (K N : ℕ) : Set DiskCode :=
  {d | ∃ (k : ℕ) (a : List ℕ) (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), k ≤ K ∧
    codeAt a d = some (diskCode y.1 y.2) ∧ Reached P k (codeLine d a) ∧ Joins (G q y) L ∧
    ∃ u ∈ Icc 0 (G q y).lifetime, ∃ v ∈ Icc 0 (G q y).lifetime,
      |u - v| ≤ timeWidth (segmentBudget q) N ∧
      ε * S18.scale A P < (G q y).distance ((G q y).blue u) ((G q y).blue v)}

theorem disk_slow (hE : I01.E9_13_actual) (hP : S19.ExpectedBandCounts) {G : ℝ → Geometry}
    (hG : ∀ ell, Drawing (G ell)) (hR : RecurrenceFor G) (hS : SameBad G) (hB : BadTimeFor (G 1))
    {a b C D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbC : b < C) (hD : 0 < D) (K : ℕ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ n in atTop, ∀ ell p, PerimeterWindow a b n p →
      diskLaw p {x | diskCode x.1 x.2 ∈
        SlowCode (G ell) ε (D * Real.log (C * S03.B n)) (C * S03.B n) K N} ≤ ENNReal.ofReal η := by
  obtain ⟨ξ, hξ, hξ4⟩ := exists_criticalExponent S02.criticalMetricExists_proved
    (S19.L10_1_of (P386.MedianExponentBound_of P383.U10_1_coldboxes_of))
  obtain ⟨e, he, hclose, -⟩ := exists_closeExponents ξ hξ4
  let c : Buffers := ⟨1, 1, 1, false⟩
  have hc : c.Admissible := ⟨le_rfl, le_rfl, le_rfl⟩
  obtain ⟨ht, htr, hrs, hss, hσ, hd, hd4, -⟩ := id he
  have hρ : 0 < e.rho := by linarith
  have hd1 := hd4.trans_le (min_le_left _ _)
  obtain ⟨c₀, hc₀, hgrow⟩ := scale_growth hE hξ (by linarith : 0 < e.sigma)
    (hσ.trans_le (min_le_left _ _))
  obtain ⟨Cr, hCr, J, N₀, hrec⟩ := hR ξ e c he hc
  obtain ⟨M₀, P₀, hP₀, hmod⟩ := modulus_bound e ξ he Cr hCr J c₀ D hc₀ hD
  obtain ⟨M₁, hlev⟩ := levels_bound hP (hG 1) ξ e c
    (hB ξ e c 512 64 he hξ hclose hc (by norm_num) (by norm_num)) ha hab hbC hη
  obtain ⟨M₂, hsmall⟩ := exists_small hρ 1 ε hε
  refine ⟨max (max M₀ (max M₁ N₀)) (max K M₂), fun M hM => ?_⟩
  have hMM₀ : M₀ ≤ M := by omega
  have hMM₁ : M₁ ≤ M := by omega
  have hMN₀ : N₀ ≤ M := by omega
  have hMK : K ≤ M := by omega
  have hMM₂ : M₂ ≤ M := by omega
  have hC : 0 < C := by linarith
  have hBt : Tendsto (fun n => C * S03.B n) atTop atTop := P70.B_tendsto.const_mul_atTop hC
  filter_upwards [hlev M hMM₁, hBt.eventually_ge_atTop P₀,
    ((Real.tendsto_log_atTop.comp hBt).const_mul_atTop hD).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hBt).eventually_ge_atTop (2 * (K + M : ℝ))]
    with n hn hPn hLn hlogn ell p hp
  refine (measure_mono ?_).trans (hn p hp)
  rintro x ⟨k, addr, q, y, hkK, haddr, hreach, hjoin, u, hu, v, hv, huv, hlong⟩
  by_contra hgood
  have hP1 : 1 < C * S03.B n := hP₀.trans_le hPn
  have hband : InPerimeterBand (C * S03.B n) k q := by
    have h := hreach.2
    rwa [codeLine_last, haddr, Option.map_some, Option.getD_some, code_perimeter] at h
  obtain ⟨hl0, hl⟩ := lifetime_bounds (hG ell) y
  have hfirst : firstLevel M k = M := by
    refine max_eq_left (Nat.ceil_le.2 ?_)
    have h1 : (k:ℝ) ≤ M := by exact_mod_cast hkK.trans hMK
    have h2 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hkR : (k:ℝ) ≤ K := by exact_mod_cast hkK
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hup : (k + M : ℝ) ≤ (1 - e.delta/2) * Real.log (C * S03.B n) := by
    simp only [Function.comp] at hlogn
    nlinarith
  have hω := hmod _ hPn (S18.scale A (C * S03.B n)) _ (hgrow _ hP1.le) (zero_le_one.trans hLn)
    le_rfl q k M hband hMM₀ (joiningModulus (G ell q y) (segmentBudget q))
    (modulus_trivial hjoin (zero_le_one.trans hLn) hl0 (Nat.cast_nonneg _)) ?_ M le_rfl hup
  · have h1 := (P1257.le_modulus hjoin (zero_le_one.trans hLn) hu hv huv).trans hω
    refine absurd h1 (not_le.2 (lt_of_le_of_lt ?_ hlong))
    have h2 := hsmall M hMM₂
    have h3 : Real.exp (-e.rho * (k + M)) ≤ Real.exp (-(e.rho * M)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hρ.le hk0])
    rw [one_mul] at h2
    unfold proposedBound
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (h3.trans h2) (scale_pos _).le
  · intro N hN hkN
    refine hrec ell q y _ _ k N (scale_pos _) hLn (hMN₀.trans hN) hjoin ?_
    by_contra hbad
    exact hgood ⟨k, N, by rwa [hfirst], hkN, addr, _, haddr, hreach, q, y, rfl,
      fun h => hbad ((hS.success ell y e c _ _ k N).2 h)⟩

def SlowRoot (G : Bool → Geometry) (ε L P : ℝ) (K N : ℕ) : Set DiskCode :=
  CrossCode P ∪ OffCode P ∪ (SlowCode (G true) ε L P K N ∪ SlowCode (G false) ε L P K N)

/-- The bad roots have small probability in one critical disk; `C` depends on `η` only. -/
theorem slowRoot_bound (hE : I01.E9_13_actual) (hP : S19.P10_6) {G : Bool → ℝ → Geometry}
    (hG : ∀ red ell, Drawing (G red ell)) (hR : ∀ red, RecurrenceFor (G red))
    (hS : ∀ red, SameBad (G red)) (hB : ∀ red, BadTimeFor (G red 1)) {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hD : 0 < D) {η : ℝ} (hη : 0 < η) : ∃ C > b, 1 ≤ C ∧ ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
      ∀ᶠ n in atTop, ∀ ell p, PerimeterWindow a b n p →
        diskLaw p {x | diskCode x.1 x.2 ∈
          SlowRoot (fun red => G red ell) ε (D * Real.log (C * S03.B n)) (C * S03.B n) K N} ≤
            ENNReal.ofReal (3 * η) := by
  obtain ⟨C₀, hC₀, hcross⟩ := cross_bound hP.1 ha hab hη
  have hbC : b < max C₀ 1 := hC₀.trans_le (le_max_left _ _)
  refine ⟨max C₀ 1, hbC, le_max_right _ _, fun K ε hε => ?_⟩
  choose N₀ hslow using fun red =>
    disk_slow hE hP.2.1 (hG red) (hR red) (hS red) (hB red) ha hab hbC hD K hε hη
  refine ⟨max (N₀ true) (N₀ false), ?_⟩
  filter_upwards [hcross _ (le_max_left _ _), hslow true _ (le_max_left _ _),
    hslow false _ (le_max_right _ _)] with n h1 h2 h3 ell p hp
  set P := max C₀ 1 * S03.B n
  set N := max (N₀ true) (N₀ false)
  have e : {x : S03.Disk p × (ℕ → Bool) | diskCode x.1 x.2 ∈
        SlowRoot (fun red => G red ell) ε (D * Real.log P) P K N} =
      ({x | diskCode x.1 x.2 ∈ CrossCode P} ∪ {x | diskCode x.1 x.2 ∈ OffCode P}) ∪
        ({x | diskCode x.1 x.2 ∈ SlowCode (G true ell) ε (D * Real.log P) P K N} ∪
          {x | diskCode x.1 x.2 ∈ SlowCode (G false ell) ε (D * Real.log P) P K N}) := rfl
  rw [e]
  calc _ ≤ (ENNReal.ofReal η + 0) + (ENNReal.ofReal η + ENNReal.ofReal η) :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (h1 p hp) (off_null P hp.1).le))
          ((measure_union_le _ _).trans (add_le_add (h2 ell p hp) (h3 ell p hp))))
    _ = _ := by
        rw [add_zero, ← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by linarith)]
        congr 1; ring

/-- The band above `C B` is at most the band above `B` plus `log C`. -/
theorem band_back {B C : ℝ} {k q K : ℕ} (hB : 0 < B) (hC : 1 ≤ C) (h : InPerimeterBand (C*B) k q)
    (hK : ⌊Real.log (B/q)⌋₊ ≤ K) : k ≤ K + 1 + ⌈Real.log C⌉₊ := by
  have hq : (0:ℝ) < q := by exact_mod_cast h.1
  have hC0 : 0 < C := by linarith
  have h1 : Real.log (B/q) < K + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hK)
  have h2 := Real.log_le_log hq h.2.2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hC0.ne' hB.ne'] at h2
  rw [Real.log_div hB.ne' hq.ne'] at h1
  have h3 := Nat.le_ceil (Real.log C)
  have : (k:ℝ) ≤ (K + 1 + ⌈Real.log C⌉₊ : ℕ) := by push_cast; linarith
  exact_mod_cast this

/-- One good sample. -/
theorem good_time {G : Bool → ℝ → Geometry} {D₀ : ℝ} (hC : Carries G D₀) {n : ℕ}
    (x : I01.FiniteSample n) {L Λ P ε : ℝ} {K N : ℕ} (hL : 1 ≤ L) (hdeg : DegreeBound x.1.1 L)
    (hΛ : D₀ * L ≤ Λ) (hP : 0 < P)
    (hgood : ∀ j, rootCode j x.1.1 x.2 ∉ SlowRoot (fun red => G red (14 * L)) ε Λ P K N)
    {z} (hz : z ∈ P1259.sphereBalancedCodes x) (hK : ∀ k, InPerimeterBand P k z.1.perimeter → k ≤ K)
    {u v : ℝ} (hu : u ∈ Icc 0 (originalTrunk x.1 z).lifetime)
    (hv : v ∈ Icc 0 (originalTrunk x.1 z).lifetime) (huv : |u - v| ≤ Real.exp (-(N:ℝ))) :
    primalDistance x.1 (site x.1 z u) (site x.1 z v) ≤ ε * S18.scale A P + Λ := by
  obtain ⟨hg, hq, j, a, ha⟩ := sphere_address x hz
  have hb := hgood j
  simp only [SlowRoot, mem_union, not_or] at hb
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
  have hqP : (z.1.perimeter : ℝ) ≤ P := by
    by_contra hc; exact h1 ⟨a, _, ha, not_le.1 hc⟩
  obtain ⟨k, hk⟩ := band_in hq hP hqP
  have hr := reached_of hP.le h1 ha hk
  obtain ⟨q, y, hy⟩ : ∃ (q : ℕ) (y : S03.Disk q × (ℕ → Bool)), diskCode y.1 y.2 = z.1 := by
    by_contra hc
    push Not at hc
    exact h2 ⟨k, a, _, ha, hr, hc⟩
  obtain ⟨hj, hd⟩ := hC n x.1 z q y L hg hq hy hL hdeg
  obtain ⟨hu', hv', hd⟩ := hd u hu v hv
  refine hd.trans (add_le_add ?_ hΛ)
  by_contra hc
  have hT : (0:ℝ) ≤ segmentBudget q := Nat.cast_nonneg _
  have huv' : |segmentBudget q * u - segmentBudget q * v| ≤ timeWidth (segmentBudget q) N := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_left huv hT
  have hbad : rootCode j x.1.1 x.2 ∈ SlowCode (G (!z.2.blue) (14 * L)) ε Λ P K N :=
    ⟨k, a, q, y, hK k hk, by rw [hy]; exact ha, hr, hj.mono hΛ, _, hu', _, hv', huv', not_le.1 hc⟩
  cases h : (!z.2.blue) <;> rw [h] at hbad
  · exact h4 hbad
  · exact h3 hbad

/-- The event of `P508.Gap6` for the central start. -/
def slowFailure (n K : ℕ) (ε r : ℝ) : Set (I01.FiniteSample n) :=
  {x | ∃ i : Fin (P1259.sphereTrunks x).length, (P1259.sphereTrunks x)[i].band ≤ K ∧
    ∃ u ∈ Icc 0 (P1259.sphereTrunks x)[i].lifetime, ∃ v ∈ Icc 0 (P1259.sphereTrunks x)[i].lifetime,
      |u - v| ≤ r ∧ ε * b n <
        primalDistance x.1 (siteDart n (blueRepresentative x.1 ((P1259.sphereTrunks x)[i].curve u)))
          (siteDart n (blueRepresentative x.1 ((P1259.sphereTrunks x)[i].curve v)))}

/-- **`P508.Gap6`** for any two drawings of the disks which carry the original sphere. -/
theorem times_of_drawings (hcen : P1259.CentralExists) (hL : S19.L10_7) (hP : S19.P10_6)
    (hE : I01.E9_13_actual) (hU : I01.U9_6c) {G : Bool → ℝ → Geometry}
    (hG : ∀ red ell, Drawing (G red ell)) (hR : ∀ red, RecurrenceFor (G red))
    (hS : ∀ red, SameBad (G red)) (hB : ∀ red, BadTimeFor (G red 1)) {D₀ : ℝ} (hD₀ : 0 < D₀) (hC : Carries G D₀) :
    ∀ K : ℕ, ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
      finiteLaw n (slowFailure n K ε r) ≤ ENNReal.ofReal η := by
  intro K ε hε η hη
  obtain ⟨m₀, hm₀⟩ := hcen (η/4) (by positivity)
  set m := m₀ + 1 with hm
  have hm1 : (1:ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m₀]
  have ha : 0 < 1 / ((m:ℝ)+1) := by positivity
  have hab : 1 / ((m:ℝ)+1) < (m:ℝ)+1 :=
    ((div_lt_one (by linarith)).2 (by linarith)).trans (by linarith)
  obtain ⟨R, hR0, htrans⟩ := code_cut_transfer hL ha hab
  obtain ⟨A₀, hA₀, hdeg⟩ := hL.2.2
  set D := D₀ * (3 * A₀ + 1) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨C, -, hC1, hbad⟩ := slowRoot_bound hE hP hG hR hS hB ha hab.le hD
    (η := η / (12 * R)) (by positivity)
  obtain ⟨K₁, hK₁, hscale⟩ := scale_const hU hC1
  obtain ⟨N, hbad⟩ := hbad (K + 1 + ⌈Real.log C⌉₊) (ε / (2 * K₁)) (by positivity)
  refine ⟨Real.exp (-(N:ℝ)), Real.exp_pos _, ?_⟩
  have := P502.seedsLaw_probability
  filter_upwards [hm₀, (tendsto_add_atTop_nat 1).eventually htrans,
    (tendsto_add_atTop_nat 1).eventually hbad, hscale, log_unit, log_small hE (D * (2/ε)),
    unit_tendsto.eventually_ge_atTop (Real.exp 1),
    hdeg.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < η/4 by positivity)))]
    with n hm₀ htrans hbad hscale hlog hsmall hBe hdeg
  set B := S03.B (n+1)
  have hB0 : 0 < B := (Real.exp_pos 1).trans_le hBe
  have hlB : 1 ≤ Real.log B := (Real.le_log_iff_exp_le hB0).2 hBe
  have hlC : Real.log B ≤ Real.log (C*B) :=
    Real.log_le_log hB0 (le_mul_of_one_le_left hB0.le hC1)
  have hb0 : 0 ≤ b n := (S18.A_pos ..).le
  set L := max 1 (A₀ * Real.log (n + 1 : ℝ)) with hLdef
  set K' := K + 1 + ⌈Real.log C⌉₊ with hK'
  set ε' := ε / (2 * K₁) with hε'
  set S := SlowRoot (fun red => G red (14 * L)) ε' (D * Real.log (C * B)) (C * B) K' N with hSdef
  set N' : Set (ST1.Sample (ST4.size n)) :=
    {y | ¬ DegreeBound y.1 (A₀ * Real.log (n + 1 : ℝ))} with hN
  have hsub : slowFailure n K ε (Real.exp (-(N:ℝ))) ⊆
      (({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ∪ (N' ×ˢ univ)) ∪
      ({x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode true x.1.1 x.2 ∈ S} ∪
        {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode false x.1.1 x.2 ∈ S}) := by
    intro x hx
    by_contra hc
    simp only [mem_union, mem_prod, mem_univ, and_true, not_or, mem_ofPred_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have hfl : P1259.centralFlags x.1.1 m ≠ [] := fun h => h1 (flags_mono (by omega) _ h)
    have h2 : DegreeBound x.1.1 (A₀ * Real.log (n + 1 : ℝ)) := by
      by_contra h; exact h2 h
    have hgood : ∀ j, rootCode j x.1.1 x.2 ∉ S := by
      rintro (_ | _) h
      · exact h4 ⟨hfl, h⟩
      · exact h3 ⟨hfl, h⟩
    have hdL : DegreeBound x.1.1 L := fun a =>
      ⟨(h2 a).1.trans (le_max_right _ _), (h2 a).2.trans (le_max_right _ _)⟩
    have hLB : D₀ * L ≤ D * Real.log B := by
      have : L ≤ (3 * A₀ + 1) * Real.log B := by
        refine max_le (by nlinarith) ?_
        nlinarith [mul_le_mul_of_nonneg_left hlog hA₀.le]
      rw [hDdef, mul_assoc]; exact mul_le_mul_of_nonneg_left this hD₀.le
    obtain ⟨i, hiK, u, hu, v, hv, huv, hlong⟩ := hx
    have el : (P1259.sphereTrunks x).length = (P1259.sphereBalancedCodes x).length :=
      List.length_map _
    have hi : i.val < (P1259.sphereBalancedCodes x).length := el ▸ i.isLt
    set z := (P1259.sphereBalancedCodes x)[i.val] with hz
    have et : (P1259.sphereTrunks x)[i] = originalTrunk x.1 z := by
      change (P1259.sphereTrunks x)[i.val] = _
      simp only [P1259.sphereTrunks, List.getElem_map, hz]
    rw [et] at hiK hu hv hlong
    -- a larger logarithmic allowance only enlarges the bad set
    have hgood' : ∀ j, rootCode j x.1.1 x.2 ∉
        SlowRoot (fun red => G red (14 * L)) ε' (D * Real.log B) (C * B) K' N := by
      intro j h
      apply hgood j
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr (h.imp ?_ ?_) <;>
        · rintro ⟨k, a, q, y, e0, e1, e2, e3, e4⟩
          exact ⟨k, a, q, y, e0, e1, e2, e3.mono (mul_le_mul_of_nonneg_left hlC hD.le), e4⟩
    have hmem : z ∈ P1259.sphereBalancedCodes x := List.getElem_mem hi
    have hd := good_time hC x (le_max_left _ _) hdL hLB (show 0 < C * B by positivity) hgood' hmem
      (fun k hk => band_back hB0 hC1 hk hiK) hu hv huv
    have h5 : ε' * S18.scale A (C*B) ≤ ε / 2 * b n := by
      calc _ ≤ ε' * (K₁ * b n) := mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = _ := by rw [hε']; field_simp
    have h6 : D * Real.log B ≤ ε / 2 * b n := by
      have h7 := hsmall 1 one_pos
      have h8 : Real.exp (-(⌊Real.log (B / (1:ℕ))⌋₊ : ℝ)/16) ≤ 1 :=
        Real.exp_le_one_iff.2 (by
          have : (0:ℝ) ≤ (⌊Real.log (B / (1:ℕ))⌋₊ : ℝ) := Nat.cast_nonneg _
          linarith)
      have h9 : D * (2/ε) * Real.log B ≤ b n :=
        h7.trans (mul_le_of_le_one_right hb0 h8)
      have := mul_le_mul_of_nonneg_left h9 (half_pos hε).le
      calc D * Real.log B = ε / 2 * (D * (2/ε) * Real.log B) := by field_simp
        _ ≤ _ := this
    refine absurd (hlong.trans_le hd) (not_lt.2 ?_)
    linarith
  have hr : ∀ j, finiteLaw n {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode j x.1.1 x.2 ∈ S} ≤
      ENNReal.ofReal (η/4) := fun j => by
    refine (code_root_bound S j m).trans ((htrans S j _ (hbad (14 * L))).trans ?_)
    rw [← ENNReal.ofReal_mul hR0.le]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; field_simp; norm_num
  have h0 : finiteLaw n ({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ≤ ENNReal.ofReal (η/4) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]; exact hm₀
  have h1 : finiteLaw n (N' ×ˢ univ) ≤ ENNReal.ofReal (η/4) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]
    have e : ST1.sampleMeasure (ST4.size n) N' = ST1.FiniteModel.finiteModelMeasure (ST4.size n)
        {c | ¬ DegreeBound c (A₀ * Real.log (n + 1 : ℝ))} := by
      rw [← P266.sampleMeasure_fst, Measure.map_apply P266.measurable_class
        MeasurableSpace.measurableSet_top]
      rfl
    rw [e]; exact hdeg.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add h0 h1))
    ((measure_union_le _ _).trans (add_le_add (hr true) (hr false)))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; linarith

/-- **`P508.Gap6`** from named statements. -/
theorem Gap6_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect) (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S08.P5_9) (hE : CriticalFK.I01.E9_13_actual) (hU : CriticalFK.I01.U9_6c) : CriticalFK.P508.Gap6 := by
  intro _ hrec _ hP hbad hL _ _
  obtain ⟨D₀, hD₀, hc⟩ := CriticalFK.P1742.CarriesAll_of
  exact times_of_drawings (P1259.CentralExists_of h1 h2 h3 h4) hL hP hE hU drawing_ok
    (drawing_recurrence hrec) drawing_same (badTimeFor_drawing hbad) hD₀ hc

end CriticalFK.P1258
#print axioms CriticalFK.P1258.Gap6_of
