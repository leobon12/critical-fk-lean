import CriticalFK.P85Prefactor
import CriticalFK.P85Loops

/-! Expected tested number of loops of one type in the retained window. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03 ST1

theorem model_integrable {n : ℕ+} (g : ST1.F n → ℝ) :
    Integrable g (FiniteModel.finiteModelMeasure n) := Integrable.of_finite

/-- Expectation of the cut test with the filling volume in place of the blue area. -/
theorem tested_integral (hr : U3_ring) (n : ℕ+) {k l : ℕ} (hkl : 0 < k+l) (G : ℕ → ℝ) {C : ℝ}
    (hG : ∀ j, |G j| ≤ C) :
    ∫ M, testedLoop k l (fun q => G (diskVolume q.2.1)) M ∂FiniteModel.finiteModelMeasure n =
      ringPrefactor n k l/(n:ℕ) * core n k l G := by
  have hn : ((n:ℕ):ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [hr.2.2.1 n k l hkl _ ⟨C, fun q => hG _⟩, ← ring_core]
  field_simp

theorem count_integral (hr : U3_ring) (n : ℕ+) {k l : ℕ} (hkl : 0 < k+l) :
    ∫ M, (loopTypeCount k l M : ℝ) ∂FiniteModel.finiteModelMeasure n = expectedRingCount n k l :=
  hr.2.1 n k l hkl

theorem expected_nonneg (hr : U3_ring) (n : ℕ+) {k l : ℕ} (hkl : 0 < k+l) :
    0 ≤ expectedRingCount n k l := by
  rw [← count_integral hr n hkl]
  exact integral_nonneg fun M => Nat.cast_nonneg _

theorem typed_integral_le (hr : U3_ring) (n : ℕ+) {k l : ℕ} (hkl : 0 < k+l) {φ : ℝ → ℝ} {C : ℝ}
    (h : ∀ (M : ST1.F n) L, |φ (blueArea (representative M) L)| ≤ C) :
    |∫ M, typedLoop k l φ M ∂FiniteModel.finiteModelMeasure n| ≤ C * expectedRingCount n k l := by
  rw [← count_integral hr n hkl, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (model_integrable _)
    (ae_of_all _ fun M => typed_abs_le k l M (h M))

theorem typed_main (hr : U3_ring) (har : U3_areaError) (hs : U3_scaling) (hz : E3_1a)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ+) (k l : ℕ), N ≤ n → scaleWindow a b n k → centralWindow k l →
      |(∫ M, typedLoop k l (fun u => ψ (k/B n, u)) M ∂FiniteModel.finiteModelMeasure n) -
        ringKernel k l * tau n k * ∫ v in (0:ℝ)..1, dens ψ (k/B n) v| ≤
        ringKernel k l * tau n k * η := by
  have hb := ha.trans hab
  obtain ⟨A, hA1, hA⟩ := test_bound hψ ha b
  obtain ⟨J, hJ0, hJ⟩ := limit_bound hψ ha b
  obtain ⟨C, N₁, hC, -, h₁⟩ := core_one_bound hs ha hab
  set e : ℝ := min 1 (η/(6*(J+1))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have heJ : e*(J+1) ≤ η/6 := by
    have : e ≤ η/(6*(J+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have he6 : e ≤ η/6 := by nlinarith
  have hF : ContinuousOn (fun p : ℝ × ℝ => ψ (p.1, clip p.2)) (Ioi 0 ×ˢ univ) :=
    hψ.comp (f := fun p : ℝ × ℝ => (p.1, clip p.2))
      (by have := clip_continuous; fun_prop) fun p hp => ⟨hp.1, clip_mem _⟩
  set w : ℝ := η/(6*C) with hw
  obtain ⟨δ, hδ, hmod⟩ := uniform_modulus hF ha b 2 w (by positivity)
  obtain ⟨N₂, h₂⟩ := har.2.2 (3*b) (min 1 (δ/2)) (by positivity) (by positivity)
  obtain ⟨N₃, -, h₃⟩ := window_geometry ha hab one_pos
  obtain ⟨N₄, hN4, h₄⟩ := prefactor_limit hs hz ha hab he0
  obtain ⟨N₅, -, h₅⟩ := core_uniform hs ha hab hψ he0
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)),
    hN4.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun n k l hn hwin hc => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hn
  have hn1 : 1 ≤ (n:ℕ) := n.pos
  obtain ⟨hB, -, -, g3, -, -⟩ := h₃ n k l n3 hwin hc
  have hkl : ((k+l:ℕ):ℝ) ≤ 3*b*B n := by
    have h1 := (div_le_iff₀ hB).mp hwin.2
    have h2 := (div_le_iff₀ hB).mp g3
    push_cast; linarith
  have hk0 : 0 < k := by
    have h1 := (le_div_iff₀ hB).mp hwin.1
    have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  have hkl0 : 0 < k+l := by omega
  set s : ℝ := k/B n with hs'
  set G : ℕ → ℝ := fun j => ψ (s, clip (j/(2*(n:ℕ)))) with hG
  set P : ℝ := ringPrefactor n k l/(n:ℕ) with hP
  set T : ℝ := ringKernel k l * tau n k with hT
  have hT0 : 0 ≤ T := mul_nonneg (ringKernel_nonneg _ _) (tau_nonneg hB k)
  have hPT := (h₄ n k l n4 hwin hc).2
  have hP2 : |P| ≤ 2*T := by
    have h1 := abs_le.mp hPT
    have h2 : T*e ≤ T := mul_le_of_le_one_right hT0 he1
    rw [abs_le]; constructor <;> linarith
  have hcu := h₅ n k l n5 hwin hc
  have hc1 := h₁ n k l n1 hwin hc
  -- compare the actual loop with the cut
  have hE1 : |(∫ M, typedLoop k l (fun u => ψ (s, u)) M ∂FiniteModel.finiteModelMeasure n) -
      P * core n k l G| ≤ w * expectedRingCount n k l := by
    rw [hP, ← tested_integral hr n hkl0 G (fun j => hA s hwin _),
      ← integral_sub (model_integrable _) (model_integrable _), ← count_integral hr n hkl0,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (model_integrable _) (ae_of_all _ fun M => ?_)
    refine tested_error hr (fun u => ψ (s, u)) _ M fun m q ho hq => ?_
    have h1 := h₂ n m k l q.1 q.2.1 q.2.2 n2 hkl ho hq
    obtain ⟨-, a0, a1, -⟩ := har.2.1 n (representative m.map) m.loop
    have h3 := abs_le.mp (h1.trans (min_le_left _ _))
    have h4 := h1.trans (min_le_right _ _)
    have h5 := hmod s s (blueArea (representative m.map) m.loop)
      (diskVolume q.2.1/(2*((n:ℕ):ℝ))) hwin hwin ⟨by linarith, by linarith⟩
      ⟨by linarith [h3.2], by linarith [h3.1]⟩ (by simpa) (by linarith)
    simpa only [clip_eq (show blueArea (representative m.map) m.loop ∈ Icc (0:ℝ) 1 from
      ⟨a0, a1⟩)] using h5
  have hE2 : w * expectedRingCount n k l ≤ T*(η/3) := by
    have hex : expectedRingCount n k l ≤ 2*T*C := by
      rw [expected_core hn1]
      have h0 : 0 ≤ core n k l (fun _ => 1) := by
        rw [← constrainedArea_mass hn1]; exact ENNReal.toReal_nonneg
      calc _ ≤ |P| * core n k l (fun _ => 1) := by gcongr; exact le_abs_self _
        _ ≤ 2*T*C := by gcongr
    calc _ ≤ w*(2*T*C) := by gcongr
      _ = T*(η/3) := by rw [hw]; field_simp; ring
  set I : ℝ := ∫ v in (0:ℝ)..1, dens ψ s v with hI
  have hJs : |I| ≤ J := hJ s hwin
  have hE3 : |P * core n k l G - T*I| ≤ T*(η/2) := by
    have e1 : P * core n k l G - T*I = P*(core n k l G - I) + (P-T)*I := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2*T*e + T*e*J := by gcongr
      _ = T*(e + e*(J+1)) := by ring
      _ ≤ T*(η/2) := by gcongr; linarith
  have := abs_sub_le (∫ M, typedLoop k l (fun u => ψ (s, u)) M ∂FiniteModel.finiteModelMeasure n)
    (P * core n k l G) (T*I)
  nlinarith
end CriticalFK.P85
