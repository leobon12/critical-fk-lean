import CriticalFK.P1501
import CriticalFK.P578Main
import CriticalFK.P393

/-! Gap 4 of P578: the sum over the free runs at one length, then over the lengths. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1501
open CriticalFK.I01 CriticalFK.P578

theorem ring_mass (side : F14.Side) {runs : List ℕ} (h : 0 < runs.length) {t : ℝ}
    (ht : t ≤ S03.cStar⁻¹ ^ 2 * S03.f runs.sum) :
    ENNReal.ofReal t * chunkMass runs ≤ S20.markedMass (ringStep side runs) := by
  have h1 : S20.markedMass (ringStep side runs) =
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f runs.sum) * chunkMass runs := by
    unfold chunkMass
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    unfold S20.markedMass ringStep
    congr 1
    split_ifs
    · simp only [S08.markedWeight, ite_eq_left h]; ring
    · simp only [S08.markedWeight, List.length_reverse, List.sum_reverse, ite_eq_left h]; ring
  rw [h1]
  gcongr

theorem tsum_four {A : Type*} (u v w z : A → ℝ≥0∞) :
    ∑' p : A × A × A × A, u p.1 * (v p.2.1 * (w p.2.2.1 * z p.2.2.2)) =
      (∑' a, u a) * ((∑' a, v a) * ((∑' a, w a) * ∑' a, z a)) := by
  simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- One length: the four free lists together have mass at least 1/16. -/
theorem one_length {e : PassageCase} {P t : ℝ} {X Y : List ℕ} {k m : ℕ} (side : F14.Side)
    (h1 : 1 ≤ seamNear e P) (h2 : seamNear e P ≤ seamFar e P)
    (hm : seamFar e P ≤ m) (hm' : m + seamFar e P + 1 ≤ k)
    (hk1 : (jump e : ℝ) * P ≤ k) (hk2 : (k : ℝ) ≤ 2 * jump e * P)
    (hX : ChunkFits e P X) (hY : ChunkFits e P Y)
    (hv : 12 * ((e.regime.v : ℝ) / 1000 * P) ≤ k) (hv0 : 0 < (e.regime.v : ℝ) / 1000 * P)
    (hn : 4 * (k : ℝ) ≤ ((e.regime.v : ℝ) / 1000 * P) ^ 2)
    (ht : ∀ l : ℕ, (k : ℝ) / 2 ≤ l → (l : ℝ) ≤ 2 * k → t ≤ S03.cStar⁻¹ ^ 2 * S03.f l) :
    ENNReal.ofReal t * (chunkMass X * chunkMass Y) * (1/2 * (1/2 * (1/2 * (1/2)))) ≤
      ∑' runs : List ℕ, if runs.length = k ∧ RingFits e P X Y runs m
        then S20.markedMass (ringStep side runs) else 0 := by
  set ε := (e.regime.v : ℝ) / 1000 * P with hε
  set N := seamNear e P
  set F := seamFar e P
  have near : ∀ n ≤ k, (1/2 : ℝ≥0∞) ≤ ∑' a : List ℕ, if Near n ε a then chunkMass a else 0 := by
    intro n hnk
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    exact near_mass hv0 (by linarith)
  let Q : Set (List ℕ × List ℕ × List ℕ × List ℕ) := {p | Near (m - F) ε p.1 ∧
    Near (N - 1) ε p.2.1 ∧ Near N ε p.2.2.1 ∧ Near (k - m - F - 1) ε p.2.2.2}
  let φ : Q → List ℕ := fun p => assemble X Y p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  have hφ : Function.Injective φ := by
    rintro ⟨⟨a,b,d,c⟩,ha,hb,hd,hc⟩ ⟨⟨a',b',d',c'⟩,ha',hb',hd',hc'⟩ h
    change a ++ (X ++ (b ++ (d ++ (Y ++ c)))) = a' ++ (X ++ (b' ++ (d' ++ (Y ++ c')))) at h
    obtain ⟨r1,h⟩ := List.append_inj h (ha.1.trans ha'.1.symm)
    have h := List.append_cancel_left h
    obtain ⟨r2,h⟩ := List.append_inj h (hb.1.trans hb'.1.symm)
    obtain ⟨r3,h⟩ := List.append_inj h (hd.1.trans hd'.1.symm)
    have r4 := List.append_cancel_left h
    subst r1 r2 r3 r4
    rfl
  let g : List ℕ × List ℕ × List ℕ × List ℕ → ℝ≥0∞ := fun p =>
    (if Near (m - F) ε p.1 then chunkMass p.1 else 0) *
    ((if Near (N - 1) ε p.2.1 then chunkMass p.2.1 else 0) *
    ((if Near N ε p.2.2.1 then chunkMass p.2.2.1 else 0) *
     (if Near (k - m - F - 1) ε p.2.2.2 then chunkMass p.2.2.2 else 0)))
  have hg : (1/2 * (1/2 * (1/2 * (1/2))) : ℝ≥0∞) ≤ ∑' p, g p := by
    refine le_trans ?_ (tsum_four (fun a => if Near (m - F) ε a then chunkMass a else 0)
      (fun a => if Near (N - 1) ε a then chunkMass a else 0)
      (fun a => if Near N ε a then chunkMass a else 0)
      (fun a => if Near (k - m - F - 1) ε a then chunkMass a else 0)).ge
    exact mul_le_mul' (near _ (by omega)) (mul_le_mul' (near _ (by omega))
      (mul_le_mul' (near _ (by omega)) (near _ (by omega))))
  have hgQ : ∑' p, g p = ∑' p : Q, g p := by
    refine (tsum_subtype_eq_of_support_subset fun p hp => ?_).symm
    rw [Function.mem_support] at hp
    by_contra hc
    apply hp
    change ¬ (_ ∧ _ ∧ _ ∧ _) at hc
    by_cases c1 : Near (m - F) ε p.1
    · by_cases c2 : Near (N - 1) ε p.2.1
      · by_cases c3 : Near N ε p.2.2.1
        · have c4 : ¬ Near (k - m - F - 1) ε p.2.2.2 := fun c4 => hc ⟨c1,c2,c3,c4⟩
          simp [g, c4]
        · simp [g, c3]
      · simp [g, c2]
    · simp [g, c1]
  calc _ ≤ ENNReal.ofReal t * (chunkMass X * chunkMass Y) * ∑' p : Q, g p := by
        rw [← hgQ]; gcongr
    _ = ∑' p : Q, ENNReal.ofReal t * (chunkMass X * chunkMass Y) * g p :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p : Q, (fun runs : List ℕ => if runs.length = k ∧ RingFits e P X Y runs m
        then S20.markedMass (ringStep side runs) else 0) (φ p) := by
        refine ENNReal.tsum_le_tsum ?_
        rintro ⟨⟨a,b,d,c⟩,ha,hb,hd,hc⟩
        have hfit := fits h1 h2 hm hm' hk1 hk2 hX hY hv ha hb hd hc
        change _ ≤ if (assemble X Y a b d c).length = k ∧ RingFits e P X Y
          (assemble X Y a b d c) m then S20.markedMass (ringStep side (assemble X Y a b d c)) else 0
        rw [ite_eq_left hfit]
        have hs := hfit.2.2.2
        rw [hfit.1] at hs
        refine le_trans (le_of_eq ?_) (ring_mass side (hfit.1 ▸ (by omega : 0 < k)) (ht _ hs.1 hs.2.1))
        simp only [g]
        rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hd, ite_eq_left hc, assemble_mass, mul_assoc]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hφ (fun runs : List ℕ =>
        if runs.length = k ∧ RingFits e P X Y runs m
          then S20.markedMass (ringStep side runs) else 0)

/-- The weight `f` on a band of order `P`. -/
theorem weight_band {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀, ∀ l : ℕ,
    a * unitPerimeter r ≤ l → (l : ℝ) ≤ b * unitPerimeter r →
      c * Real.log r / unitPerimeter r ^ 2 ≤ S03.cStar⁻¹ ^ 2 * S03.f l := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, -, hf⟩, -⟩ := P75.U3_criticalDisk_of P73.E3_3_of
  have hs : 0 < S03.cStar := by unfold S03.cStar F03.cStar; positivity
  set s := S03.cStar⁻¹ ^ 2 with hsdef
  have hs0 : 0 < s := by positivity
  refine ⟨s * C₁ / (8 * b ^ 2), max (Real.exp 8) (max (1 / a ^ 2) (1 / b)), by positivity,
    fun r hr j hj hj' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hl : 8 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have u1 : r ≤ unitPerimeter r := (P393.clock_upper r1).1
  set P := unitPerimeter r
  have hP0 : 0 < P := by linarith
  rw [div_le_iff₀ (by positivity)] at r2 r3
  have q3 : 1 ≤ b * P := by nlinarith
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have l1 : Real.log r ≤ 2 * Real.log ((j : ℝ) + 2) := by
    calc Real.log r ≤ Real.log (((j : ℝ) + 2) ^ 2) := by
          refine Real.log_le_log hr0 ?_
          have : a * r ≤ (j : ℝ) + 2 := by nlinarith
          calc r ≤ r * (r * a ^ 2) := by nlinarith
            _ = (a * r) ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = _ := by rw [Real.log_pow]; norm_num
  have l2 : (j : ℝ) + 1 ≤ 2 * b * P := by linarith
  calc s * C₁ / (8 * b ^ 2) * Real.log r / P ^ 2
      = s * (C₁ * (Real.log r / 2) / (2 * b * P) ^ 2) := by field_simp; ring
    _ ≤ s * (C₁ * Real.log ((j : ℝ) + 2) / ((j : ℝ) + 1) ^ 2) := by
        have : 0 < Real.log ((j : ℝ) + 2) := by linarith
        gcongr; linarith
    _ ≤ _ := by gcongr; exact (hf j).1

/-- The sum over rings is the sum over the lengths of the sums at one length. -/
theorem lengths_le (B : Finset ℕ) (T : List ℕ → ℕ → Prop) (w : List ℕ → ℝ≥0∞) :
    ∑ k ∈ B, ∑' l : List ℕ, (if l.length = k ∧ T l k then w l else 0) ≤
      ∑' l : List ℕ, if T l l.length then w l else 0 := by
  refine (ENNReal.sum_le_tsum B).trans ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [tsum_eq_single l.length fun k hk => ite_eq_right fun h => hk h.1.symm]
  simp

theorem Gap4_of : CriticalFK.P578.Gap4 := by
  intro e he hb
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := he
  have hJ : (20 : ℝ) ≤ jump e := by
    have : (20 : ℚ) ≤ jump e := by unfold jump; linarith
    exact_mod_cast this
  have hvJ : (e.regime.v : ℝ) ≤ jump e := by
    have : e.regime.v ≤ jump e := by unfold jump; linarith
    exact_mod_cast this
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast h5
  have hD : 20 * (e.regime.v : ℝ) < e.regime.D := by exact_mod_cast h6
  set J : ℝ := ((jump e : ℚ) : ℝ) with hJdef
  set v : ℝ := ((e.regime.v : ℚ) : ℝ) with hvdef
  have hJ0 : 0 < J := by linarith
  obtain ⟨c,r₀,hc,hw⟩ := weight_band (a := J / 2) (b := 4 * J) (by positivity) (by positivity)
  have hpi := Real.pi_pos
  refine ⟨J / 2 * c * (Real.pi ^ 2 / 2) / 16, max r₀ (max (Real.exp 8) (8000000 * J / v ^ 2)),
    by positivity, ?_⟩
  intro r hr P side m hm X Y hX hY
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r2
  have hl : 8 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have u1 : r ≤ P := (P393.clock_upper r2).1
  have hPe : P = (2 / Real.pi ^ 2) * r * Real.log r := rfl
  have hw := hw r r1
  change ∀ l : ℕ, J / 2 * P ≤ l → (l : ℝ) ≤ 4 * J * P → c * Real.log r / P ^ 2 ≤ _ at hw
  have hP0 : 0 < P := by linarith
  have r4 : 8000000 * J ≤ P * v ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at r3
    exact r3.trans (by gcongr)
  have r5 : 8000000 ≤ v * P := by
    have : 8000000 * J ≤ (v * P) * J := r4.trans (by
      calc P * v ^ 2 = v * P * v := by ring
        _ ≤ _ := by gcongr)
    exact le_of_mul_le_mul_right this hJ0
  have hJP : v * P ≤ J * P := by gcongr
  have hN1 : 1 ≤ seamNear e P := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hNF : seamNear e P ≤ seamFar e P := by
    refine Nat.le_floor ?_
    have a1 : (seamNear e P : ℝ) < v * P + 1 := Nat.ceil_lt_add_one (by positivity)
    have a2 : 20 * v * P ≤ e.regime.D * P := by gcongr
    linarith
  set t := c * Real.log r / P ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  set B := Finset.Icc ⌈J * P⌉₊ ⌊2 * J * P⌋₊
  have hB : J / 2 * P ≤ B.card := by
    have e1 : (⌈J * P⌉₊ : ℝ) < J * P + 1 := Nat.ceil_lt_add_one (by positivity)
    have e2 : 2 * J * P < ⌊2 * J * P⌋₊ + 1 := Nat.lt_floor_add_one _
    have e3 : ⌊2 * J * P⌋₊ + 1 ≤ B.card + ⌈J * P⌉₊ := by rw [Nat.card_Icc]; omega
    have e4 : ((⌊2 * J * P⌋₊ : ℝ) + 1) ≤ B.card + ⌈J * P⌉₊ := by exact_mod_cast e3
    linarith
  have hcc : J / 2 * c * (Real.pi ^ 2 / 2) / 16 / r = J / 2 * P * t / 16 := by
    rw [ht, hPe]
    have : Real.log r ≠ 0 := by linarith
    field_simp
  have h16 : (1/2 * (1/2 * (1/2 * (1/2))) : ℝ≥0∞) = ENNReal.ofReal (1/16) := by
    have : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [this, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hcc]
  calc _ ≤ ENNReal.ofReal (B.card * (t * (1/16))) * (chunkMass X * chunkMass Y) := by
        gcongr
        calc J / 2 * P * t / 16 = J / 2 * P * (t * (1/16)) := by ring
          _ ≤ _ := by gcongr
    _ = ∑ _k ∈ B, ENNReal.ofReal t * (chunkMass X * chunkMass Y) *
          (1/2 * (1/2 * (1/2 * (1/2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, h16, ENNReal.ofReal_mul ht0]
        ring
    _ ≤ ∑ k ∈ B, ∑' runs : List ℕ, if runs.length = k ∧ RingFits e P X Y runs (m k)
          then S20.markedMass (ringStep side runs) else 0 := Finset.sum_le_sum fun k hk => by
        have hk1 := Finset.mem_Icc.1 hk
        have g1 : J * P ≤ k := Nat.ceil_le.1 hk1.1
        have g2 : (k : ℝ) ≤ 2 * J * P := (Nat.le_floor_iff (by positivity)).1 hk1.2
        obtain ⟨m1,m2⟩ := hm k g1 g2
        refine one_length side hN1 hNF m1 m2 g1 g2 hX hY ?_ (by positivity) ?_ fun l l1 l2 =>
          hw l (by linarith) (by linarith)
        · linarith
        · have : 8000000 * J * P ≤ P * v ^ 2 * P := by gcongr
          calc 4 * (k : ℝ) ≤ 8000000 * J * P / 1000000 := by linarith
            _ ≤ P * v ^ 2 * P / 1000000 := by gcongr
            _ = _ := by ring
    _ ≤ _ := lengths_le B (fun l k => RingFits e P X Y l (m k)) _

end CriticalFK.P1501
