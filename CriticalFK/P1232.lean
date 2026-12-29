import CriticalFK.P1232Read
import CriticalFK.P909Contracts
import CriticalFK.P910Regular
import CriticalFK.P908

/-! P1232: numbers and areas one level deeper, read back from the children. `Linked` is `P909.Linked` with one more clause: no number of a child fan
is an end of its start window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open S48 P658 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `P909.Linked` with the clause on the ends of the windows. -/
def Linked (Φ : FanSpace T Z) (M : Master T) (d : ℕ) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) : Prop :=
  RootMatch Φ X w z ∧ ∃ (A : ℕ → P842.Tapes) (ν : ℕ → M.N),
    (∀ n, P842.GoodSeeds (X n).2 ∧ (∀ i, P842.GoodSeeds (P842.rawTapes (w n) (X n, A n) i)) ∧
      ∀ i, P657.DenseSeeds (P842.childTapes (w n) (X n) (P842.rawTapes (w n) (X n, A n)) i)) ∧
    (∀ i, Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) (ν i), M.marks (ν i))) ∧
    (∀ i j, M.marks (ν i) [] (j + 1) ≠ (kidStart Φ.start (Φ.path z []) i).2.1 ∧
      M.marks (ν i) [] (j + 1) ≠ (kidStart Φ.start (Φ.path z []) i).2.2) ∧
    ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ChildNear (M.fan (kidStart Φ.start (Φ.path z []) i))
      (P799.windows (w n) (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)) d ε
      ((P842.output (w n) (X n, A n)).2 (pick (rich (w n) (X n)).1 i)) (ν i)

/-- Text of `P909.LinkedNumbers` for the corrected `Linked`. -/
def LinkedNumbers : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → ∀ (d : ℕ) (M : Master T), M.Good → ∀ (k : ℕ → ℕ) (w : ℕ → Window), Approaches Φ k w →
    ∀ Q : Measure ((ℕ → FanInput) × Z), SequenceLaw Φ k Q → (∀ᵐ z ∂Q, Linked Φ M d z.1 w z.2) →
      ∀ᵐ z ∂Q, NumberConvergence Φ z.1 w z.2 (d + 1) ∧ ∀ a : List ℕ, a.length = d + 1 → AreaConvergence Φ z.1 w z.2 a

theorem seed_ne (c : ℝ) : ∀ᵐ u ∂I01.seedLaw, u ≠ c := by
  unfold I01.seedLaw
  exact ae_restrict_of_ae (Measure.ae_ne volume c)

/-- The source and an entry of the root list do not add up to the whole rim. -/
theorem turn_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ j, Φ.marks z [] 0 + Φ.marks z [] (j + 1) ≠ 1 := by
  obtain ⟨h1, -, -, hp, h2, h3, h4, -⟩ := h
  have hu : IsProbabilityMeasure unitLaw := P660.unit_prob h1
  have h5 : Φ.law.map Φ.marks = Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw := by
    have e := congrArg (Measure.map Prod.snd) h4
    have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h1.2.1.comp (h2 [])).prodMk h3
    rw [Measure.map_map measurable_snd hm] at e
    refine e.trans ?_
    change Measure.snd _ = _
    rw [Measure.snd_prod]
  have h6 : Φ.law.map (fun z => Φ.marks z []) = Measure.infinitePi fun _ : ℕ => I01.seedLaw := by
    have e := congrArg (Measure.map fun m : List ℕ → ℕ → ℝ => m []) h5
    rw [Measure.map_map (by fun_prop) h3] at e
    exact e.trans (Measure.infinitePi_map_eval _ _)
  refine ae_all_iff.2 fun j => ?_
  have h7 : ∀ᵐ m ∂(Measure.infinitePi fun _ : ℕ => I01.seedLaw), m 0 + m (j + 1) ≠ 1 := by
    have hi := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => I01.seedLaw) (X := fun _ x => x) fun _ => measurable_id
    have h8 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply (0 : ℕ)).aemeasurable
      (measurable_pi_apply (j + 1)).aemeasurable).1
      (hi.indepFun (show (0 : ℕ) ≠ j + 1 by omega))
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] at h8
    have h9 : ∀ᵐ p ∂(I01.seedLaw.prod I01.seedLaw), p.1 + p.2 ≠ 1 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≠ 1} := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
      refine (Measure.ae_prod_iff_ae_ae hm).2 (.of_forall fun x => ?_)
      filter_upwards [seed_ne (1 - x)] with y hy h0
      exact hy (by linarith)
    rw [← h8] at h9
    exact ae_of_ae_map (f := fun m : ℕ → ℝ => (m 0, m (j + 1)))
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply (j + 1))).aemeasurable h9
  rw [← h6] at h7
  exact ae_of_ae_map (((measurable_pi_apply []).comp h3).aemeasurable) h7

/-- **The corrected text of `P909.LinkedNumbers`.** -/
theorem LinkedNumbers_of : LinkedNumbers := by
  intro Ω Z _ _ _ _ T Φ hΦ d M _ k w hw Q hQ hL
  have hper : ∀ᵐ z ∂Q, ∀ n, (z.1 n).1.1 = k n := ae_all_iff.2 fun n => by
    have h := P842.fanLaw_per (k n)
    rw [← hQ.2.1 n] at h
    exact ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) h
  have hlim : ∀ᵐ z ∂Q, Regular Φ z.2 ∧ (P908.Typical (Φ.path z.2) (Φ.marks z.2) (startRim Φ.start) ∧ (∀ a, P908.Plain (Φ.path z.2 a))) ∧
      ∀ j, Φ.marks z.2 [] 0 + Φ.marks z.2 [] (j + 1) ≠ 1 := by
    have h : ∀ᵐ z ∂Φ.law, Regular Φ z ∧ (P908.Typical (Φ.path z) (Φ.marks z) (startRim Φ.start) ∧ (∀ a, P908.Plain (Φ.path z a))) ∧
        ∀ j, Φ.marks z [] 0 + Φ.marks z [] (j + 1) ≠ 1 := by
      filter_upwards [P910.FanRegular_of Ω Z T Φ hΦ, P908.typical_ae hΦ, turn_ae hΦ] with z h1 h2 h3
      exact ⟨h1, ⟨h2.1, h2.2.1⟩, h3⟩
    rw [← hQ.2.2] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [hL, hper, hlim] with z ⟨h1, A, ν, h2, h3, h4, h5⟩ h6 ⟨h7, ⟨h8, h9⟩, h10⟩
  have hs : Setup Φ M d z.1 w z.2 A ν := {
    root := h1, good := h2, sub := h3, ends := h4, child := h5, plain := h9, reg := h7, turn := h10
    edge := fun j => by
      have h11 := h8.ends [] j fun c hc hne => absurd (List.prefix_nil.1 hc) hne
      have h12 : (startRim Φ.start).birth = [] := (start_std _).1
      change P908.list _ (startRim Φ.start) j ≠ _ ∧ P908.list _ (startRim Φ.start) j ≠ _ at h11
      unfold P908.list at h11
      rwa [h12] at h11
    fits := fun n => by rw [h6 n]; exact hw.2 n }
  exact hs.read

/-- The corrected text in the form of `P909.Gap7`; its four hypotheses are not needed. -/
theorem Gap7_repaired : FanBranch → CallerExplores → RootsFree → FanJumpSizes → LinkedNumbers := fun _ _ _ _ => LinkedNumbers_of

end CriticalFK.P1232
#print axioms CriticalFK.P1232.LinkedNumbers_of
