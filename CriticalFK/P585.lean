import CriticalFK.P585Choice
import CriticalFK.P585Limit
import CriticalFK.P583
import CriticalFK.P666Graph

/-! P585: (11.21), p.210, for the actual codes. The number of codes with total count `v`
times the mass (11.20) of one code. The general inputs (11.4), (11.9) and U11.6a are proved
theorems; the only hypothesis is (11.20). -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P585
open CriticalFK.I01

section Family
variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

theorem mass_zero (F : S22.AddressFamily) (ρ lambda A a Cp Cs : ℝ) (n : ℕ) (c : F.Code n)
    (h : F.assignments n c = 0) : massAt F ρ lambda A a Cp Cs n c = 0 := by
  have : IsEmpty (Fin (F.assignments n c)) := ⟨fun i => by have := i.isLt; omega⟩
  simp [massAt]

/-- The cost of a code with an exact choice is the cost of one of them. -/
theorem cost_attained (δ : ℕ × ℕ × ℕ) (c : f.Code w) (lambda : ℝ)
    (h0 : (f.family w δ).assignments 0 c ≠ 0) :
    ∃ q ∈ f.admissible w δ c,
      (f.family w δ).cost lambda 0 c = costOf f w (AddressFrame.graphOf q) lambda := by
  have hne : Nonempty (Fin ((f.family w δ).assignments 0 c)) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
  unfold S22.AddressFamily.cost
  rw [ite_eq_right h0]
  obtain ⟨i, hi⟩ := (Set.range_nonempty (fun i : Fin ((f.family w δ).assignments 0 c) =>
    costOf f w (AddressFrame.graphOf ((f.admissible w δ c).equivFin.symm i).1) lambda)).csInf_mem
      (Set.finite_range _)
  exact ⟨_, ((f.admissible w δ c).equivFin.symm i).2, hi.symm⟩

end Family

/-- Candidates lie in one interval of width `T exp(-N)`. -/
theorem candidates_close (c : S20.ScaleParameters) (s : S20.LargeParameters) (interval : ℕ)
    (t t' : ℤ) (ht : t ∈ mainCandidates c s interval) (ht' : t' ∈ mainCandidates c s interval) :
    |(t : ℝ) - t'| ≤ 1 * s.T * Real.exp (-(s.N : ℝ)) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 ht'
  obtain ⟨-, -, -, -, h1, h2⟩ := Finset.mem_filter.1 hk
  obtain ⟨-, -, -, -, h3, h4⟩ := Finset.mem_filter.1 hk'
  unfold S19.timeWidth at h1 h2 h3 h4
  have e1 : ((Int.ofNat k : ℤ) : ℝ) = k := by simp
  have e2 : ((Int.ofNat k' : ℤ) : ℝ) = k' := by simp
  rw [e1, e2, abs_le]
  constructor <;> linarith

/-- (11.21), p.210, for the actual codes. -/
theorem E11_21_actual_of (h1 : CriticalFK.I01.E11_20_actual) :
    CriticalFK.I01.E11_21_actual := by
  intro ξ e B Cb aPlus bMinus A a slope Cshell hB he haP hPM hMb hA ha hslope hsh
  obtain ⟨Cabs, hCabs, hcov⟩ := P666.E11_9_of
  refine ⟨Cabs + 2, by linarith, fun d hd ε' hε => ?_⟩
  have h1a : 1 < e.a := he.2.2.2.2.2.2.2.1
  have hb : 0 < e.b := by linarith
  -- the constants: `λ`, `θ`, `β`, then the tolerance, then `R₀`
  obtain ⟨μ, hμ0, hμ1, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1/2 ∧ 3/2 * μ ≤ ε'/8 :=
    ⟨min (1/4) (ε'/12), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), by linarith [min_le_right (1/4) (ε'/12)]⟩
  have hexp : ShellExponents (1/2 - μ) (1 - μ) (1 - μ/2) :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨Cs, hCs, h1⟩ := h1 ξ e B Cb aPlus bMinus (1/2 - μ) (1 - μ) (1 - μ/2) A a
    (Cshell (1/2 - μ) (1 - μ) (1 - μ/2)) hB hexp hA ha (hsh _ _ _)
  obtain ⟨C, hC, R₁, hR₁, h1⟩ := h1 d
  obtain ⟨R₂, hR₂, hlarge⟩ := large_ratio C slope (Cs + 3) (ε'/12) (by linarith)
  refine ⟨1/2 - μ, 1 - μ, 1 - μ/2, ε'/8/C, hexp, by positivity, max R₁ R₂,
    hR₁.trans (le_max_left _ _), fun R hR base Cpath h => ?_⟩
  have hR64 : 64 ≤ R := hR₁.trans ((le_max_left _ _).trans hR)
  obtain ⟨hl1, hl2, hl3⟩ := hlarge R ((le_max_right _ _).trans hR)
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  intro s K η hs hK hη
  obtain ⟨a₀, ha₀, h1⟩ := h1 R ((le_max_left _ _).trans hR) (ε'/8/C) base slope Cpath
    (by positivity) h s K η hs hK hη
  obtain ⟨C₉, hC₉, hcov⟩ := hcov d R h 1 aPlus bMinus e.b hd (by omega) one_pos
    (by linarith) hPM hMb
  -- the errors
  have hx := P583.labelErr_uniform d hb hlog hs.2.2.2.1 hK.2.1
  have hE₁ := entErr_uniform d R hx
  have hE₂ := covErr_uniform hC₉.le hlog.le hs.2.2.2.1 hK.2.1 hK.2.2 hη
  have hE₄ : S21.UniformError fun n => d * Real.log R / ((s n).N : ℝ) :=
    ⟨fun n => by positivity,
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs.2.2.2.1)⟩
  refine ⟨fun n => a₀ n + entErr d R (P583.labelErr d e.b (Real.log R) (s n).N (K n)) +
    5/4 * covErr C₉ (Real.log R) (s n).N (K n) (η n) +
    3/2 * (|base| * P583.labelErr d e.b (Real.log R) (s n).N (K n)) +
    d * Real.log R / ((s n).N : ℝ), ⟨fun n => ?_, ?_⟩, ?_⟩
  · have e0 := ha₀.1 n
    have e1 := hE₁.1 n
    have e2 := hE₂.1 n
    have e3 := mul_nonneg (abs_nonneg base) (hx.1 n)
    have e4 := hE₄.1 n
    dsimp only at e1 e2 e3 e4 ⊢
    linarith
  · simpa using (((ha₀.2.add hE₁.2).add (hE₂.2.const_mul (5/4))).add
      ((hx.2.const_mul |base|).const_mul (3/2))).add hE₄.2
  filter_upwards [h1, P583.scale_facts hR64 hs 1, hs.2.2.2.1.eventually_gt_atTop 0]
    with n h1 hn hN interval φ hφ U hU
  intro f w hw δ v
  have hT : 0 < f.scales.T := by
    have h0 := (hn 0 (Nat.zero_le _)).1
    rw [S21.r_zero] at h0
    exact h0
  have hN' : (0:ℝ) < (s n).N := by exact_mod_cast hN
  have hfN : f.scales.N = (s n).N := rfl
  have hR2 : 2 ≤ f.scales.R := by change 2 ≤ R; omega
  have hlinks : (d : ℝ) + w.links ≤
      P583.labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N := by
    have h2 := P583.labels_le (d := d) hb hlog hN (hK.1 n) rfl (P583.probes_card (f := f))
    have h3 : ((w.links : ℕ) : ℝ) ≤ f.probes.card * d := by exact_mod_cast P583.links_le hw
    have h4 : (0:ℝ) ≤ f.probes.card * d := by positivity
    linarith
  have hcovn : Coverage f w
      (Cabs * (s n).N + d * ((aPlus - 1) + (e.b - bMinus)) * (s n).N +
        covErr C₉ (Real.log R) (s n).N (K n) (η n) * (s n).N)
      (d * (e.b - 1) * (s n).N + covErr C₉ (Real.log R) (s n).N (K n) (η n) * (s n).N) := by
    intro D hD hDb hDt
    have h2 := hcov _ _ (K n) φ D f.scales (f.failed w) hD hDb rfl rfl
      (by rw [hfN]; exact_mod_cast hN) hT (hK.1 n) hφ hDt
    have h3 := covErr_le hC₉.le hlog hN (hK.1 n) hw.2.2.2
    exact ⟨h2.1.trans (add_le_add le_rfl h3), h2.2.trans (add_le_add le_rfl h3)⟩
  have hV0 : 0 ≤ Real.log R * (v : ℝ) := mul_nonneg hlog.le (Nat.cast_nonneg v)
  have htol : C * (ε'/8/C) = ε'/8 := by field_simp
  have hmass : ∀ c ∈ (Finset.univ.filter (f.Keep w)).filter (fun c => c.total w.depth = v),
      massAt (f.family w δ) f.offset (1/2 - μ) A a Cpath (Cshell (1/2 - μ) (1 - μ) (1 - μ/2)) 0 c ≤
        ENNReal.ofReal (Real.exp
          (S22.addressExponent (Cabs + 2) d aPlus bMinus e.b (s n).N (Real.log R * v) +
            ε' * ((s n).N + Real.log R * v) +
            (a₀ n + entErr d R (P583.labelErr d e.b (Real.log R) (s n).N (K n)) +
              5/4 * covErr C₉ (Real.log R) (s n).N (K n) (η n) +
              3/2 * (|base| * P583.labelErr d e.b (Real.log R) (s n).N (K n)) +
              d * Real.log R / ((s n).N : ℝ)) * ((s n).N + Real.log R * v) -
          (Real.log R * v + 3 * v + entErr d R (P583.labelErr d e.b (Real.log R) (s n).N (K n)) *
            ((s n).N + Real.log R * v)))) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    have hkeep : f.Keep w c := (Finset.mem_filter.1 hc1).2
    by_cases h0 : (f.family w δ).assignments 0 c = 0
    · rw [mass_zero _ _ _ _ _ _ _ _ _ h0]; exact bot_le
    obtain ⟨q, hq, hcost⟩ := cost_attained δ c (1/2 - μ) h0
    have hvol : vol f w c = Real.log R * v := by unfold vol; rw [hc2]; rfl
    have hFV : (f.family w δ).V 0 c = Real.log R * v := hvol
    have h2 := h1 interval φ hφ U hU w hw δ c hc1
    rw [hFV, hcost] at h2
    refine h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_sub_iff_add_le'.2 ?_)))
    have hg := choice_gain (lambda := 1/2 - μ) hT hR2 (mul_nonneg hb.le hN'.le) (by linarith)
      hcovn (fun t ht t' ht' => candidates_close _ (s n) interval t t' ht ht') hkeep q hq
    rw [hvol] at hg
    have hbase : base * ((d + w.links : ℕ) : ℝ) ≤
        |base| * P583.labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N := by
      push_cast
      calc base * ((d:ℝ) + w.links) ≤ |base| * ((d:ℝ) + w.links) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |base| * (P583.labelErr d e.b (Real.log R) (s n).N (K n) * (s n).N) :=
            mul_le_mul_of_nonneg_left hlinks (abs_nonneg _)
        _ = _ := by ring
    have hgN : (d:ℝ) * f.scales.g ≤ d * Real.log R / ((s n).N : ℝ) * (s n).N :=
      le_of_eq (by change (d:ℝ) * Real.log R = _; field_simp)
    refine (exponent (Rinv := (R:ℝ)⁻¹) (tol := ε'/8/C) (C := C) (Cs := Cs) (μ := μ)
      (cost := costOf f w (AddressFrame.graphOf q) (1/2 - μ)) (s := slope / R)
      (M := max (Real.log R * v - 2 * d * e.b * (s n).N) 0)
      (Cabs := Cabs) (Q := d * ((aPlus - 1) + (e.b - bMinus)) * (s n).N)
      (m := d * (e.b - 1) * (s n).N) (a₂ := covErr C₉ (Real.log R) (s n).N (K n) (η n))
      (a₀ := a₀ n) (a₁ := entErr d R (P583.labelErr d e.b (Real.log R) (s n).N (K n)))
      hN'.le hV0 hlog rfl ?_ rfl rfl hbase hgN (hE₂.1 n) (mul_nonneg (abs_nonneg _) (hx.1 n))
      (hE₄.1 n) hμ2 htol.le (by linarith) hl2 (by linarith) hε.le).trans (le_of_eq ?_)
    · refine hg.trans (le_of_eq ?_)
      have e1 : (1/2 - (1/2 - μ) : ℝ) = μ := by ring
      rw [e1]; rfl
    · unfold S22.addressExponent; ring
  have hfin := count_mul _ _ (codes_card hd hR2 hN' hlinks v) hmass
  refine hfin.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  exact add_sub_cancel _ _

#print axioms E11_21_actual_of
end CriticalFK.P585
