import CriticalFK.P1398Walk
import CriticalFK.P398Scales
import CriticalFK.I01DefsActual10Model

/-! The inner gaps of the levels of one residue class, and their local mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1398
open S08 P574 I01

lemma gap_law (u n : ℕ) (z : Fin 2 → ℤ) :
    raw {y | inc y u (u+n) = z} = rawWordLaw S03.cStar S03.f S03.gTilde n
      {w | ∀ a, S20.integerHeight w n a = z a} := by
  have hr : raw.map (fun (x : ℕ → RawMove) (i : Fin n) => x (u + i.val)) =
      rawWordLaw S03.cStar S03.f S03.gTilde n := by
    rw [iid_comp rho (f := fun i : Fin n => u + i.val) fun i j h => Fin.ext (by simpa using h)]
    exact Measure.infinitePi_eq_pi _
  rw [← hr, Measure.map_apply (by fun_prop) .of_discrete]
  congr 1
  ext y
  simp only [mem_ofPred_eq, preimage_ofPred_eq, funext_iff]
  refine forall_congr' fun a => ?_
  have : S20.integerHeight (fun i : Fin n => y (u + i.val)) n a = inc y u (u+n) a := by
    unfold S20.integerHeight inc moveCoord
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun i => if (y (u+i)).1 = (if a = 0 then F14.Side.left else F14.Side.right)
        then (y (u+i)).2 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases a <;> simp [i.isLt]
  rw [this]

lemma gap_mass {lam Λ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ Λ) : ∃ C r₀ : ℝ, 0 < C ∧ ∀ r ≥ r₀,
    ∀ u v : ℕ, u ≤ v → lam * r ≤ ((v-u : ℕ) : ℝ) → ((v-u : ℕ) : ℝ) ≤ Λ * r →
      GapMass u v (ENNReal.ofReal (C / ((2 / Real.pi ^ 2) * r * Real.log r) ^ 2)) := by
  obtain ⟨C,r₀,hC,-,h⟩ := P393.RawJointUpperMass_of P73.E3_3_of lam Λ h0 h1
  refine ⟨C,r₀,hC,fun r hr u v huv h2 h3 z => ?_⟩
  have := gap_law u (v-u) z
  rw [Nat.add_sub_cancel' huv] at this
  rw [this]
  exact h r hr (v-u) h2 h3 z

/-- The next smaller retained block of the class lies nearer than this. -/
def innerEdge (e : PassageCase) (ρ r : ℝ) : ℕ :=
  max ⌊(e.regime.outerBefore : ℝ) * (ρ * r)⌋₊ ⌊(e.regime.outerAfter : ℝ) * (ρ * r)⌋₊

/-- Number of lattice points of one offset box. -/
def boxCard (e : PassageCase) (P : ℝ) : ℕ :=
  (Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)).card

lemma boxCard_eq (e : PassageCase) (P : ℝ) : boxCard e P = 2 * recordBound e P + 1 := by
  rw [boxCard, Int.card_Icc]; omega

lemma boxCard_le {e : PassageCase} (hb : 0 < e.bound) {P : ℝ} (hP : 1 ≤ P) :
    (boxCard e P : ℝ) ≤ (2 * e.bound + 3) * P := by
  have hb' : (0:ℝ) < e.bound := by exact_mod_cast hb
  have h := Nat.ceil_lt_add_one (show 0 ≤ (e.bound : ℝ) * P by positivity)
  rw [boxCard_eq]
  push_cast
  unfold recordBound
  nlinarith

lemma edge_facts {e : PassageCase} (he : e.regime.Valid) {ρ r : ℝ}
    (h1 : (e.regime.outerBefore : ℝ) * ρ ≤ e.regime.eta / 2)
    (h2 : (e.regime.outerAfter : ℝ) * ρ ≤ e.regime.eta / 2)
    (hr : 0 < r) (hr' : 4 ≤ e.regime.eta * r) :
    innerEdge e ρ r ≤ innerCut e r ∧
    (e.regime.eta : ℝ) / 4 * r ≤ ((innerCut e r - innerEdge e ρ r : ℕ) : ℝ) ∧
    ((innerCut e r - innerEdge e ρ r : ℕ) : ℝ) ≤ e.regime.eta * r := by
  have hη : (0:ℝ) < e.regime.eta := by exact_mod_cast he.1
  have hle : (innerEdge e ρ r : ℝ) ≤ e.regime.eta / 2 * r := by
    unfold innerEdge
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · by_cases h : 0 ≤ (e.regime.outerBefore : ℝ) * (ρ * r)
      · refine (Nat.floor_le h).trans ?_
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hr.le
      · rw [Nat.floor_of_nonpos (not_le.1 h).le]; push_cast; positivity
    · by_cases h : 0 ≤ (e.regime.outerAfter : ℝ) * (ρ * r)
      · refine (Nat.floor_le h).trans ?_
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hr.le
      · rw [Nat.floor_of_nonpos (not_le.1 h).le]; push_cast; positivity
  have h3 : (e.regime.eta : ℝ) * r < innerCut e r + 1 := Nat.lt_floor_add_one _
  have h4 : (innerCut e r : ℝ) ≤ e.regime.eta * r := Nat.floor_le (by positivity)
  have h5 : (innerEdge e ρ r : ℝ) ≤ innerCut e r := by linarith
  have h6 : innerEdge e ρ r ≤ innerCut e r := by exact_mod_cast h5
  refine ⟨h6,?_,?_⟩ <;> rw [Nat.cast_sub h6]
  · linarith
  · linarith [(Nat.cast_nonneg (innerEdge e ρ r) : (0:ℝ) ≤ _)]

lemma cut_le {e : PassageCase} (he : e.regime.Valid) {r : ℝ} (hr : 0 < r) (b : Bool) :
    innerCut e r ≤ outerCut e r b := by
  have h := he.2.1
  rw [lt_min_iff] at h
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hr.le)
  cases b
  · simpa using (by exact_mod_cast h.1.le : (e.regime.eta : ℝ) ≤ e.regime.outerBefore)
  · simpa using (by exact_mod_cast h.2.le : (e.regime.eta : ℝ) ≤ e.regime.outerAfter)

lemma edge_outer {e : PassageCase} (he : e.regime.Valid) {ρ r r' : ℝ} (h : r' ≤ ρ * r) (b : Bool) :
    outerCut e r' b ≤ innerEdge e ρ r := by
  have hv := he.2.1
  rw [lt_min_iff] at hv
  have h1 : (0:ℝ) ≤ e.regime.outerBefore := by exact_mod_cast (he.1.trans hv.1).le
  have h2 : (0:ℝ) ≤ e.regime.outerAfter := by exact_mod_cast (he.1.trans hv.2).le
  cases b
  · exact le_trans (Nat.floor_le_floor (by simpa using mul_le_mul_of_nonneg_left h h1)) (le_max_left _ _)
  · exact le_trans (Nat.floor_le_floor (by simpa using mul_le_mul_of_nonneg_left h h2)) (le_max_right _ _)

/-- All units of the levels are eventually large. -/
lemma units_large {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (M : ℝ) :
    ∀ᶠ n in atTop, 0 < (s n).T ∧ ∀ i ∈ S20.logLevels c (s n), M ≤ levelTime c (s n) i := by
  have hv := hs.1
  have he := hv.1
  unfold S19.Exponents.Admissible at he
  have hR : (0:ℝ) < Real.log c.shellRatio :=
    Real.log_pos (by exact_mod_cast (show 1 < c.shellRatio from hv.2.2.2.2.2.2.2))
  have hδ : 0 < c.exponents.delta := (P398.valid_facts hv).1
  have ha : 0 < c.aPlus := by
    have : 0 < c.exponents.a := by linarith [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
    exact this.trans hv.2.1
  have hlog : Tendsto (fun n => c.exponents.delta / 2 * Real.log (s n).pStar) atTop atTop :=
    (Real.tendsto_log_atTop.comp hs.2.1).const_mul_atTop (by positivity)
  filter_upwards [P398.units hs 0, hlog.eventually_ge_atTop (Real.log (max M 1))] with n hn hl
  have hy : ∀ i ∈ S20.logLevels c (s n), 0 ≤ Real.log c.shellRatio * i ∧
      Real.log c.shellRatio * i ≤ c.exponents.b * (s n).N + 0 := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.1 hi
    have h1' : c.aPlus * (s n).N / Real.log c.shellRatio ≤ i := Int.ceil_le.1 h1
    have h2' : (i:ℝ) ≤ c.bMinus * (s n).N / Real.log c.shellRatio := Int.le_floor.1 h2
    rw [div_le_iff₀ hR] at h1'
    rw [le_div_iff₀ hR] at h2'
    have hN : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
    have h3 : c.bMinus * (s n).N ≤ c.exponents.b * (s n).N :=
      mul_le_mul_of_nonneg_right hv.2.2.2.1.le hN
    exact ⟨by nlinarith [mul_nonneg ha.le hN], by nlinarith⟩
  have hT : 0 < (s n).T := (hn 0 le_rfl (by
    have hb := (P398.valid_facts hv).2.1
    have : (0:ℝ) ≤ (s n).N := Nat.cast_nonneg _
    have : 0 ≤ c.exponents.b * (s n).N := by nlinarith
    linarith)).1
  refine ⟨hT, fun i hi => ?_⟩
  obtain ⟨-,h2,-⟩ := hn _ (hy i hi).1 (hy i hi).2
  have h3 : 0 < levelTime c (s n) i := mul_pos hT (Real.exp_pos _)
  exact (le_max_left M 1).trans ((Real.log_le_log_iff (by positivity) h3).1 (hl.trans h2))

lemma level_ratio (c : S20.ScaleParameters) (s : S20.LargeParameters) (hT : 0 < s.T)
    (hR : 0 < Real.log c.shellRatio) {i j : ℤ} {m : ℕ} (h : i + m ≤ j) :
    levelTime c s j ≤ Real.exp (-(Real.log c.shellRatio * m)) * levelTime c s i := by
  unfold levelTime S20.tangentTime
  have h' : (i:ℝ) + m ≤ j := by exact_mod_cast h
  rw [show Real.exp (-(Real.log c.shellRatio * m)) * (s.T * Real.exp (-(Real.log c.shellRatio * i))) =
    s.T * Real.exp (-(Real.log c.shellRatio * m) + -(Real.log c.shellRatio * i)) by
      rw [Real.exp_add]; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hT.le
  nlinarith

abbrev lvlCut (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase) (i : ℤ) : ℕ :=
  innerCut e (levelTime c s i)
abbrev lvlOut (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase) (b : Bool)
    (i : ℤ) : ℕ := outerCut e (levelTime c s i) b
abbrev lvlBox (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase) (i : ℤ) : ℕ :=
  boxCard e (levelPerimeter c s i)

/-- One constant for each level of a residue class, at every base. -/
theorem class_bound {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) {e : PassageCase} (he : e.regime.Valid) (hb : 0 < e.bound) :
    ∃ (m : ℕ) (D : ℝ), 0 < m ∧ 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ (S : Finset ℤ) (t : ℕ),
      S ⊆ S20.logLevels c (s n) → (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      (∀ i ∈ S, lvlOut c (s n) e false i ≤ t) →
      ∀ f : ℤ → Words → Offsets → ℝ≥0∞,
        (∀ i ∈ S, ∀ w, ∑' o, f i w o ≤ (lvlBox c (s n) e i : ℝ≥0∞) ^ 4) →
        ∫⁻ y, ∏ i ∈ S, (1 + f i (wordsAt t (lvlCut c (s n) e i) (lvlOut c (s n) e false i)
          (lvlOut c (s n) e true i) y) (offsetsAt t (lvlCut c (s n) e i) y)) ∂raw ≤
          (1 + ENNReal.ofReal D) ^ S.card := by
  have hη : (0:ℝ) < e.regime.eta := by exact_mod_cast he.1
  have hR : (0:ℝ) < Real.log c.shellRatio :=
    Real.log_pos (by exact_mod_cast (show 1 < c.shellRatio from hs.1.2.2.2.2.2.2.2))
  have hρ : Tendsto (fun m : ℕ => Real.exp (-(Real.log c.shellRatio * m))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hR)
  have hsmall : ∀ x : ℝ, ∀ᶠ m : ℕ in atTop,
      x * Real.exp (-(Real.log c.shellRatio * m)) ≤ e.regime.eta / 2 := fun x => by
    have := hρ.const_mul x
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  obtain ⟨m,hm0,hm1,hm2⟩ := ((eventually_gt_atTop 0).and
    ((hsmall e.regime.outerBefore).and (hsmall e.regime.outerAfter))).exists
  set ρ := Real.exp (-(Real.log c.shellRatio * m)) with hρdef
  obtain ⟨C,r₀,hC,hmass⟩ := gap_mass (lam := (e.regime.eta : ℝ) / 4) (Λ := e.regime.eta)
    (by positivity) (by linarith)
  refine ⟨m, (C * (2 * e.bound + 3)^2)^2, hm0, by positivity, ?_⟩
  filter_upwards [units_large hs (max (max r₀ (Real.exp 8)) (4 / e.regime.eta))] with n hn S t hSL hS ht f hf
  obtain ⟨hT,hn⟩ := hn
  have hbig : ∀ i ∈ S, r₀ ≤ levelTime c (s n) i ∧ Real.exp 8 ≤ levelTime c (s n) i ∧
      4 ≤ e.regime.eta * levelTime c (s n) i ∧ 0 < levelTime c (s n) i := fun i hi => by
    have h := hn i (hSL hi)
    have h8 := ((le_max_right _ _).trans (le_max_left _ _)).trans h
    refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h, h8, ?_, (Real.exp_pos 8).trans_le h8⟩
    have := (le_max_right _ _).trans h
    rwa [div_le_iff₀' hη] at this
  have hedge := fun i hi => edge_facts (ρ := ρ) he hm1 hm2 (hbig i hi).2.2.2 (hbig i hi).2.2.1
  have hcutb := fun i hi => cut_le he (hbig i hi).2.2.2 false
  have hcuta := fun i hi => cut_le he (hbig i hi).2.2.2 true
  have hgap : ∀ i ∈ S, ∀ u v : ℕ, u ≤ v →
      v - u = innerCut e (levelTime c (s n) i) - innerEdge e ρ (levelTime c (s n) i) →
      GapMass u v (ENNReal.ofReal (C / (levelPerimeter c (s n) i)^2)) := fun i hi u v huv h =>
    hmass _ (hbig i hi).1 u v huv (h ▸ (hedge i hi).2.1) (h ▸ (hedge i hi).2.2)
  refine all_scales S t (lvlCut c (s n) e) (fun i => innerEdge e ρ (levelTime c (s n) i))
    (lvlOut c (s n) e false) (lvlOut c (s n) e true) f
    (fun i => ENNReal.ofReal (C / (levelPerimeter c (s n) i)^2))
    (fun i => (lvlBox c (s n) e i : ℝ≥0∞) ^ 4) _ (fun i hi => (hedge i hi).1) hcutb hcuta ht
    ?_ ?_ ?_ hf ?_
  · intro i hi j hj hij
    have h := level_ratio c (s n) hT hR (hS i hi j hj hij)
    exact ⟨edge_outer he h false, edge_outer he h true⟩
  · intro i hi
    have h1 := (hedge i hi).1
    have h2 := (hcutb i hi).trans (ht i hi)
    refine hgap i hi _ _ (by dsimp only [lvlCut]; omega) (by dsimp only [lvlCut]; omega)
  · intro i hi
    have h1 := (hedge i hi).1
    exact hgap i hi _ _ (by dsimp only [lvlCut]; omega) (by dsimp only [lvlCut]; omega)
  · intro i hi
    have h8 := (hbig i hi).2.1
    have hP : 1 ≤ levelPerimeter c (s n) i := by
      have h1 : (1:ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
      exact (h1.trans h8).trans (P393.clock_upper h8).1
    have hP0 : 0 < levelPerimeter c (s n) i := by linarith
    have hbox := boxCard_le hb hP
    have hb' : (0:ℝ) < e.bound := by exact_mod_cast hb
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (C / (levelPerimeter c (s n) i)^2)^2 * (lvlBox c (s n) e i : ℝ)^4 ≤
        (C / (levelPerimeter c (s n) i)^2)^2 * ((2 * e.bound + 3) * levelPerimeter c (s n) i)^4 := by
          gcongr
      _ = _ := by field_simp

end CriticalFK.P1398
