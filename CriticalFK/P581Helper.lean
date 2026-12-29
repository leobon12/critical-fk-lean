import CriticalFK.P581Alt
import CriticalFK.P581Charge

/-! P581: the helper of a protected half near a limit reading: an accessible helper which starts next to the
label has the origin test, and an earlier run which consumes the label has the record test
(Lemma 11.1 (iii), pp. 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- The aperture of the protected half in the limit. -/
abbrev lim {d : ℕ} (x : PassageArray d) (a : Fin d) (b : S21.Bit) : ApertureReading d :=
  (x 0 a).aperture b.coordinate (!b.forward)

def hread (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) (a : Fin c.moment) (b : S21.Bit) (k : ℕ) :
    HelperReading :=
  helperReading p.2.1.1 p.2.1.2 (rad s p) (unit s p) a b.coordinate (!b.forward) k

def charge (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) (a : Fin c.moment) (b : S21.Bit) (k : ℕ) :
    Option Charge := chargeAt p.2.1.1 p.2.1.2 (rad s p) a b.coordinate (!b.forward) k

/-- The auxiliary tag reads an actual charge in the aperture of the half `b`. -/
def Reads (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) (a : Fin c.moment) (b : S21.Bit)
    (g : S21.AuxiliaryTag c.moment) : Prop :=
  ∃ q k, charge s p a b k = some q ∧
    taggedHelper p.2.1.1 p.2.1.2 (rad s p) a g = q.observation (p.2.1.1.trace.fillingAt q.aperture.step)

theorem near_helper (x : PassageArray c.moment) (a : Fin c.moment) (b : S21.Bit) (k : Fin (2*c.moment)) :
    Tendsto (fun p => hread s p a b k) (near c buffers s interval x) (𝓝 ((lim x a b).helper k)) :=
  ((continuous_helper k).continuousAt.tendsto).comp
    (near_zero_aperture (buffers := buffers) (s := s) (interval := interval) x a _ _)

theorem near_available {x : PassageArray c.moment} {a : Fin c.moment} {b : S21.Bit} {κ : Fin (2*c.moment)}
    (hav : ((lim x a b).helper κ).available = true) :
    ∀ᶠ p in near c buffers s interval x, (hread s p a b κ).available = true :=
  ((P574.helperHomeo.continuous.snd.fst.continuousAt.tendsto).comp
    (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually
      ((isOpen_discrete {true}).mem_nhds hav)

/-- Close to the limit the charge exists and its neighbourhood has not been consumed. -/
theorem near_charge {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} {κ : Fin (2*c.moment)} (hav : ((lim x a b).helper κ).available = true)
    (hcon : ∀ k < κ, ((lim x a b).helper k).consumption = ∞) (δ : ℝ) :
    ∀ᶠ p in near c buffers s interval x, ∃ q, charge s p a b κ = some q ∧
      ∀ k < κ.1, ENNReal.ofReal δ < consumptionDistance p.2.1.1 p.2.1.2 q.aperture.step k q.slot /
        ENNReal.ofReal (unit s p) := by
  have h1 : ∀ᶠ p in near c buffers s interval x, ∀ k < κ, ENNReal.ofReal δ < (hread s p a b k).consumption := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k < κ
    · have := ((continuous_dist2 true).continuousAt.tendsto).comp
        (near_helper (buffers := buffers) (s := s) (interval := interval) x a b k)
      refine (this.eventually_const_lt (u := ENNReal.ofReal δ) ?_).mono fun p h _ => h
      change _ < ((lim x a b).helper k).consumption
      rw [hcon k hk]; exact ENNReal.ofReal_lt_top
    · exact Eventually.of_forall fun p h => absurd h hk
  filter_upwards [h1, near_available (buffers := buffers) (s := s) (interval := interval) hav] with p h2 h3
  obtain ⟨q,hq,-⟩ := P580.available_read h3
  refine ⟨q,hq,fun k hk => ?_⟩
  obtain ⟨h4,h5,h6,-⟩ := P580.charge_data hq
  have h7 := h2 ⟨k,hk.trans κ.2⟩ hk
  unfold hread at h7
  rw [P580.consumption_read (by rwa [← h4]) (by rw [← h4]; exact h6), ← h4] at h7
  exact h7

theorem read_unique {z : HelperSample} {d : ℕ} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2} {past : Bool}
    {k : ℕ} {q : Charge} (hq : chargeAt z t r a i past k = some q)
    (h : (helperReading z t r P a i past k).available = true) :
    (helperReading z t r P a i past k).record = S20.observeTangent (q.run.path q.tail) 0 r P ∧
      (helperReading z t r P a i past k).perimeter = (q.run.filling.1 : ℝ≥0∞) / ENNReal.ofReal P ∧
      (helperReading z t r P a i past k).seedDistance =
        P580.seedDist z t q.aperture.step q.slot k / ENNReal.ofReal P := by
  obtain ⟨q',hq',h1,h2,-,h3⟩ := P580.available_read h
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  exact ⟨h1,h2,h3⟩

theorem nat_div_lt {n : ℕ} {δ P : ℝ} (hP : 0 < P) (h : ENNReal.ofReal δ < (n : ℝ≥0∞) / ENNReal.ofReal P) :
    δ * P < n := by
  rw [← ENNReal.ofReal_natCast] at h; exact P580.div_lt hP h

theorem near_perimeter (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} {κ : Fin (2*c.moment)} (hav : ((lim x a b).helper κ).available = true)
    (hper : ((lim x a b).helper κ).perimeter = ∞) (M : ℝ) :
    ∀ᶠ p in near c buffers s interval x, ∀ q, charge s p a b κ = some q → M * unit s p < q.run.filling.1 := by
  have h1 := ((P574.helperHomeo.continuous.snd.snd.fst.continuousAt.tendsto).comp
    (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually_const_lt
      (u := ENNReal.ofReal M) (by change _ < ((lim x a b).helper κ).perimeter; rw [hper]; exact ENNReal.ofReal_lt_top)
  filter_upwards [h1, near_available (buffers := buffers) (s := s) (interval := interval) hav,
    unit_large (buffers := buffers) (interval := interval) hs 1 x] with p h2 h3 h4 q hq
  change _ < (hread s p a b κ).perimeter at h2
  unfold hread at h2
  rw [(read_unique hq h3).2.1] at h2
  exact nat_div_lt (by linarith) h2

theorem near_record (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} {κ : Fin (2*c.moment)} (hav : ((lim x a b).helper κ).available = true)
    {Q : S20.IntegerPath → ℤ → ℝ → ℝ → Prop} (h : P580.Near ((lim x a b).helper κ).record Q) :
    ∀ᶠ p in near c buffers s interval x, ∀ q, charge s p a b κ = some q →
      Q (q.run.path q.tail) 0 (rad s p) (unit s p) := by
  obtain ⟨r₀,-,h⟩ := h
  have h1 := ((P574.helperHomeo.continuous.fst.continuousAt.tendsto).comp
    (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually h
  filter_upwards [h1, near_available (buffers := buffers) (s := s) (interval := interval) hav,
    unit_large (buffers := buffers) (interval := interval) hs 1 x,
    rad_large (buffers := buffers) (interval := interval) hs r₀ x] with p h2 h3 h4 h5 q hq
  exact h2 _ _ _ _ h5 (by linarith) (read_unique hq h3).1.symm

/-- The horizon of the helper is long. -/
theorem near_horizon (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} {κ : Fin (2*c.moment)} (hav : ((lim x a b).helper κ).available = true)
    (hper : ((lim x a b).helper κ).perimeter = ∞) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ p in near c buffers s interval x, ∀ q, charge s p a b κ = some q →
      M * rad s p ≤ F14.segmentBudget q.run.filling.1 := by
  filter_upwards [near_perimeter (buffers := buffers) (interval := interval) hs hav hper (20*M),
    rad_large (buffers := buffers) (interval := interval) hs (Real.exp 6) x,
    rad_large (buffers := buffers) (interval := interval) hs (20*M) x] with p h1 h2 h3 q hq
  have := budget_large (by linarith) h2 h3 (h1 q hq).le
  linarith

/-- The test of the helper itself. -/
theorem near_origin (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} {κ : Fin (2*c.moment)} (hav : ((lim x a b).helper κ).available = true)
    (hper : ((lim x a b).helper κ).perimeter = ∞)
    (halt : S20.SingularCore ((lim x a b).helper κ).record ∨ S20.FiniteCore ((lim x a b).helper κ).record ∧
      ∃ e, S20.TangentPositive ((lim x a b).helper κ).record ⟨e,true⟩) (K : ℕ) :
    ∃ (bit : S21.Bit) (sing : Bool), ∀ᶠ p in near c buffers s interval x, ∀ q, charge s p a b κ = some q →
      ∀ J, ∀ j ∈ assigned K p, S21.OriginTest (q.observation J) bit sing (shells s p) j 1 1 := by
  have hR := ratio_ge hs
  have hRK : (0:ℝ) < (c.shellRatio:ℝ)^K := by positivity
  have hB := near_horizon (buffers := buffers) (interval := interval) hs hav hper
    (M := 2*(c.shellRatio:ℝ)^K+2) (by linarith)
  rcases halt with h | ⟨h,e,he⟩
  · refine ⟨default,true,?_⟩
    filter_upwards [hB, near_record (buffers := buffers) (interval := interval) hs hav
        (near_singular (h 0) (2 * (c.shellRatio:ℝ)^K)), near_levels hs K x,
      rad_large (buffers := buffers) (interval := interval) hs 1 x,
      unit_large (buffers := buffers) (interval := interval) hs 1 x] with p h1 h2 ⟨_,_,h3⟩ h4 h5 q hq J j hj
    obtain ⟨h6,h7,-,h8⟩ := h3 j hj
    have h9 := h1 q hq
    obtain ⟨k,i,h10,h11⟩ := h2 q hq
    refine ⟨h7.trans (le_trans (by nlinarith) h9), ?_⟩
    rw [ite_eq_left rfl]
    have hk0 : 0 ≤ k := by
      by_contra hk
      rw [zero_add, path_neg _ _ (not_le.1 hk).le, path_neg _ _ le_rfl] at h11
      simp only [sub_self, Int.cast_zero, abs_zero] at h11
      have : 0 < 2 * (c.shellRatio:ℝ)^K * unit s p := by positivity
      linarith
    have hkB : k ≤ F14.segmentBudget q.run.filling.1 := by
      have h12 := Nat.ceil_lt_add_one (by linarith : 0 ≤ rad s p)
      have h13 : (k:ℝ) ≤ F14.segmentBudget q.run.filling.1 :=
        (le_abs_self _).trans (h10.trans (le_trans (by nlinarith) h9))
      exact_mod_cast h13
    refine ⟨k,i,h10.trans h6,fun _ => hk0,?_⟩
    rw [one_mul, zero_add, obs_path q J hkB, obs_path q J (by positivity)]
    rw [zero_add] at h11
    push_cast at h11
    exact h8.trans h11.le
  · refine ⟨⟨e,true⟩,false,?_⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (2 * (c.shellRatio:ℝ)^K)
    filter_upwards [hB, near_record (buffers := buffers) (interval := interval) hs hav
        (near_positive h.1 he n one_pos le_rfl), near_levels hs K x,
      rad_large (buffers := buffers) (interval := interval) hs 1 x] with p h1 h2 ⟨_,_,h3⟩ h4 q hq J j hj
    obtain ⟨h6,h7,h8,-⟩ := h3 j hj
    have h9 := h1 q hq
    have h10 := h2 q hq
    refine ⟨h7.trans (le_trans (by nlinarith) h9), ?_⟩
    rw [ite_eq_right (by simp)]
    refine ⟨rfl, positive_bit (lo := rad s p) (top := 2 * (c.shellRatio:ℝ)^K * rad s p) (fun m hm hm' => ?_)
      (by linarith) ((Nat.le_ceil _).trans h6) h7 (by rwa [one_mul])⟩
    have h11 := h10 m (by rwa [one_mul]) (hm'.trans ((mul_le_mul_of_nonneg_right hn (by linarith)).trans
      (outer_nat _ _ (by linarith))))
    have hmB : (m:ℤ) ≤ F14.segmentBudget q.run.filling.1 := by
      have : (m:ℝ) ≤ F14.segmentBudget q.run.filling.1 := hm'.trans (le_trans (by nlinarith) h9)
      exact_mod_cast this
    unfold P580.incr at h11 ⊢
    simp only [S20.directionSign, ite_true, one_mul, zero_add] at h11 ⊢
    rwa [obs_path q J hmB, obs_path q J (by positivity)]

end CriticalFK.P581
