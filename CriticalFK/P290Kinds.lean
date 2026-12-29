import CriticalFK.P290Rand
import CriticalFK.P291Match

/-! P290, 29: the other kinds of rare pieces, and the almost sure facts for the limit disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

instance : Countable Side := by
  refine ⟨⟨fun s => if s = .left then 0 else 1, fun s t h => ?_⟩⟩
  cases s <;> cases t <;> simp_all

/-- Good beads with a large perimeter and a short bank. -/
def smallA {γ : ℝ} (M : NSet γ) (t : Side) (c η : ℝ) : Set HField := {h | h ∈ M.N ∧ c ≤ (per γ h).toReal ∧ (len γ t h).toReal ≤ η}

/-- Good beads with a large perimeter and a code which is far from the compact set of the gauge `κ`. -/
def codeA {γ : ℝ} (M : NSet γ) (κ : Code → ℝ) (c : ℝ) (j : ℕ) : Set HField := {h | h ∈ M.N ∧ c ≤ (per γ h).toReal ∧ 1 / ((j : ℝ) + 1) ≤ κ (code (P285.st γ h))}

theorem per_dil {γ : ℝ} {M : NSet γ} {h : HField} (hh : h ∈ M.N) {a : ℝ} (ha : 0 < a) : per γ (dil γ a h) = per γ h := by
  unfold P287.per; rw [len_dil (M.reg _ hh).1 ha, len_dil (M.reg _ hh).1 ha]

theorem smallA_inv {γ : ℝ} (M : NSet γ) (t : Side) (c η : ℝ) : Inv γ (smallA M t c η) := fun a ha h => by
  by_cases hh : h ∈ M.N
  · show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [per_dil hh ha, len_dil (M.reg _ hh).1 ha, M.inv a ha h]
  · exact iff_of_false (fun k => hh ((M.inv a ha h).1 k.1)) fun k => hh k.1

theorem smallA_meas {γ : ℝ} (M : NSet γ) (t : Side) (c η : ℝ) : MeasurableSet (smallA M t c η) :=
  M.meas.inter ((measurableSet_le measurable_const (measurable_per γ).ennreal_toReal).inter
    (measurableSet_le (P287.measurable_len γ t).ennreal_toReal measurable_const))

theorem codeA_inv {γ : ℝ} (M : NSet γ) (κ : Code → ℝ) (c : ℝ) (j : ℕ) : Inv γ (codeA M κ c j) := fun a ha h => by
  by_cases hh : h ∈ M.N
  · have hh' := (M.inv a ha h).2 hh
    show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [per_dil hh ha, ← P285.state_eq_st (M.reg _ hh).2, ← P285.state_eq_st (M.reg _ hh').2, (M.reg _ hh).state_dil M.le ha, M.inv a ha h]
  · exact iff_of_false (fun k => hh ((M.inv a ha h).1 k.1)) fun k => hh k.1

theorem codeA_meas {γ : ℝ} (M : NSet γ) {κ : Code → ℝ} (hκ : Continuous κ) (c : ℝ) (j : ℕ) : MeasurableSet (codeA M κ c j) :=
  M.meas.inter ((measurableSet_le measurable_const (measurable_per γ).ennreal_toReal).inter
    (measurableSet_le measurable_const (hκ.measurable.comp (measurable_code.comp (P285.measurable_st γ)))))

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}

/-- The event that some piece on the side `s` is in `A n`. -/
def Ev (θ : ℕ → ℝ) (X : ℕ → Ω → Curve) (s : Side) (A : ℕ → Set HField) (n : ℕ) : Set (Smp Ω) :=
  {x | Good (X n x.2) ∧ ∃ q, PieceOn (X n x.2) s q ∧ fd (θ n) (smp (θ n) (X n) x).1 q ∈ A n}

theorem Fam.k_small (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) (s t : Side) {c : ℝ} (hc : 0 < c)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, Qm α β P (Ev θ X s (fun n => smallA (M n) t c η) n ∩ An θ X α β w n) ≤ ε := by
  obtain ⟨e, he, H⟩ := F.rare_set I hα hαβ hw hw' hε hε'
  obtain ⟨η, hη, h⟩ := small_side I.hL I.hQ hc he t
  refine ⟨η, hη, H s (fun n => smallA (M n) t c η) (fun n => smallA_inv _ _ _ _) (fun n => smallA_meas _ _ _ _) ?_⟩
  filter_upwards [F.to_lim2.eventually h] with n hn
  exact (measure_mono fun h hh => hh.2).trans hn

theorem Fam.k_code (F : Fam P θ X Y M M₂) (I : Inp) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) (s : Side) {c : ℝ} (hc : 0 < c)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ (κ : Code → ℝ) (J : ℕ → ℕ), Tendsto J atTop atTop ∧ (∀ y, 0 ≤ κ y) ∧ (∀ y : ℕ → Code, Tendsto (fun n => κ (y n)) atTop (𝓝 0) →
        ∃ h ∈ M₂.N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 (code (state 2 h)))) ∧
      ∀ᶠ n in atTop, Qm α β P (Ev θ X s (fun n => codeA (M n) κ c (J n)) n ∩ An θ X α β w n) ≤ ε := by
  obtain ⟨e, he, H⟩ := F.rare_set I hα hαβ hw hw' hε hε'
  obtain ⟨K, hK, hKN, h⟩ := near_code I.hL I.hQ I.hC M₂ F.full₂ hc he
  obtain ⟨κ, k1, k2, k3, k4⟩ := exists_gauge hK
  obtain ⟨J, hJ, hJ'⟩ := exists_diag (p := fun j n => Bd (θ n) {h | c ≤ (per (θ n) h).toReal ∧ 1 / ((j : ℝ) + 1) ≤ κ (code (P285.st (θ n) h))} ≤ e)
    fun j => F.to_lim2.eventually (h κ k1 k2 k3 j)
  refine ⟨κ, J, hJ, k2, fun y hy => ?_, H s (fun n => codeA (M n) κ c (J n)) (fun n => codeA_inv _ _ _ _) (fun n => codeA_meas _ k1 _ _) ?_⟩
  · obtain ⟨k, hk, φ, h1, h2⟩ := k4 y hy
    obtain ⟨h, hh, rfl⟩ := hKN hk
    exact ⟨h, hh, φ, h1, h2⟩
  · filter_upwards [hJ'] with n hn
    exact (measure_mono fun h hh => hh.2).trans hn
end

/-! ## The limit disk -/

/-- What almost every cut disk at `γ = 2` has. -/
theorem ae_two : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), Good p.2 ∧ volume p.2.realTrace = 0 ∧ lenM 2 p.1 p.2.realTrace = 0 := by
  have := trunk_prob P285.near_two
  have h1 : ∀ᵐ c ∂trunkLaw 2, Good c ∧ volume c.realTrace = 0 := by
    rw [trunkLaw_two]
    filter_upwards [P289.Q5_geometry_of.1 (-1) (-1) (Or.inr rfl) (Or.inr rfl)] with c hc
    exact ⟨⟨hc.2.1, hc.2.2.1⟩, hc.2.2.2.2.1⟩
  have h2 : ∀ᵐ p ∂(beadLaw 2 2).prod (trunkLaw 2), S01.criticalChaos p.1 p.2.finiteTrace = 0 ∧ P291.cr p.1 p.2.realTrace = 0 := by
    obtain ⟨a, b⟩ := P291.line_miss (l := -1) (r := -1) (by norm_num) (by norm_num)
    rw [← trunkLaw_two] at a b
    exact P291.curve_null a b
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1, h2] with p a b
  refine ⟨a.1, a.2, ?_⟩
  rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul, b.2, mul_zero]

end CriticalFK.P290
