import CriticalFK.P155Master
import CriticalFK.P124Proxy

/-! P155, part 19: the rule for the lengths, for a random map which is conformal or constant and which does not see the field
inside a compact part of its image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06

theorem charge_ne : xi0 * (Q0 - 2) ≠ 0 := by
  obtain ⟨h0, h2, hx, -⟩ := gamma0_spec
  have hQ : 0 < Q0 - 2 := by
    have e : Q0 - 2 = (2 - gamma0) ^ 2 / (2 * gamma0) := by unfold Q0 LQGMetric.Q; field_simp; ring
    rw [e]; have : 0 < 2 - gamma0 := by linarith
    positivity
  exact (mul_pos hx hQ).ne'

theorem zero_mem : (0 : ℂ) ∈ points dWin := by rw [P104.ptsD]; exact Metric.mem_ball_self one_pos
theorem half_mem : (1 / 2 : ℂ) ∈ points dWin := by rw [P104.ptsD, mem_ball_zero_iff]; norm_num

theorem conf_congr {f g : ℂ → ℂ} {D S : Window} (hf : Conf f D S) (h : EqOn g f (points D)) : Conf g D S :=
  ⟨hf.diff.congr h, hf.inj.congr h.symm, hf.maps.congr h.symm⟩

theorem ae_rule {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {η : Measure E} [IsProbabilityMeasure η] {s : ℝ} (hs : 0 < s)
    {F : S05.D × E → ℂ → ℂ} {A : Set (S05.D × E)} (mF : ∀ z ∈ points dWin, AEMeasurable (fun w => F w z) ((S05.K 2 s).prod η))
    (hF : ∀ w, Conf (F w) dWin dWin ∨ ∃ a ∈ points dWin, EqOn (F w) (fun _ => a) (points dWin)) (hA : ∀ᵐ w ∂(S05.K 2 s).prod η, w ∈ A)
    (hI : ∀ (K : Set ℂ) (ds ds' : DiskState) (x : ℂ) (e : E), IsCompact K → SwapS K ds ds' → ((ds, x), e) ∈ A →
      Conf (F ((ds, x), e)) dWin dWin → K ⊆ F ((ds, x), e) '' points dWin → EqOn (F ((ds', x), e)) (F ((ds, x), e)) (points dWin)) :
    ∀ᵐ w ∂(S05.K 2 s).prod η, ∀ c : DiskState, (Conf (F w) dWin dWin → unitField 2 c = chg 2 dWin (F w) (unitField 2 w.1.1)) →
      S07.ProxyChange w.1.1 c (F w) := by
  obtain ⟨hN, -, -, -, -, -, -, hV⟩ := P124.D4_6_proxy_repaired_of
  have eN : {w | Conf (F w) dWin dWin} = {w | F w 0 = F w (1 / 2)}ᶜ := by
    ext w
    constructor
    · intro h h'
      have := h.inj zero_mem half_mem h'
      norm_num at this
    · intro h
      rcases hF w with h1 | ⟨a, -, h1⟩
      · exact h1
      · exact absurd ((h1 zero_mem).trans (h1 half_mem).symm) h
  have mN : NullMeasurableSet {w | Conf (F w) dWin dWin} ((S05.K 2 s).prod η) := by
    rw [eN]; exact (nullMeasurableSet_eq_fun (mF 0 zero_mem) (mF _ half_mem)).compl
  have a1 := master hN hV hs (η := η) (F := F) mN (fun z hz => (mF z hz).restrict) (fun _ h => h) hA fun K ds ds' x e hK S hA hw hKs => by
    have h := hI K ds ds' x e hK S hA hw hKs
    exact ⟨conf_congr hw h, h⟩
  have a2 := master hN hV hs (η := η) (F := fun _ => id) (N := univ) (A := univ) MeasurableSet.univ.nullMeasurableSet
    (fun z _ => aemeasurable_const) (fun _ _ => ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩) (ae_of_all _ fun _ => mem_univ _)
    fun _ _ _ _ _ _ _ _ _ _ => ⟨mem_univ _, fun _ _ => rfl⟩
  filter_upwards [a1, a2] with w h1 h2 c hc
  have h3 := (h2 (mem_univ _)).1
  rw [chg_id] at h3
  rcases hF w with h | ⟨a, ha, h⟩
  · exact change_of_goal h (hc h) (h1 h).1 h3 (h1 h).2
  · exact change_const h ha h3 charge_ne

end CriticalFK.P155
