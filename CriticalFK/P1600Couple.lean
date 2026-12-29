import CriticalFK.P1600Neut

/-! P1600: a member coupled with its limit along r: smaller sequences, new first stages, all members on one space. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1600
open P1382

/-- What a member needs: tree, embedded part, stages, intrinsic part of a stage, bits of limit events, tests. -/
structure Member (Ω T E A B : Type) [MeasurableSpace T] [MeasurableSpace E] where
  t : Ω → T
  e : Ω → E
  a : ℕ → Ω → A
  b : A → B
  w : Ω → Bits
  v : ℕ → A → Bits
  q : Kernel T E

variable {Ω T E A B : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace A]
  [MeasurableSpace B]

structure Member.Ok (m : Member Ω T E A B) (P : Measure Ω) : Prop where
  t : Measurable m.t
  e : Measurable m.e
  a : ∀ j, Measurable (m.a j)
  b : Measurable m.b
  w : Measurable m.w
  v : ∀ j, Measurable (m.v j)
  q : IsMarkovKernel m.q
  neut : Neut P m.t (fun ω j => m.b (m.a j ω)) m.e m.q

/-- On the space X with limit sample π the variables Z j are copies of (stage r j, limit bits). -/
structure Coupled (m : Member Ω T E A B) (P : Measure Ω) (r : ℕ → ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X)
    (π : X → Ω) (Z : X → ℕ → A × Bits) : Prop where
  mπ : Measurable π
  mZ : Measurable Z
  base : μ.map π = P
  law : ∀ j, μ.map (fun x => Z x j) = P.map (fun ω => (m.a (r j) ω, m.w ω))
  bits : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ j in atTop, (Z x j).2 n = m.w (π x) n
  tests : ∀ᵐ x ∂μ, Settles fun j => m.v (r j) (Z x j).1
  neut : Neut μ (m.t ∘ π) (fun x j => m.b (Z x j).1) (m.e ∘ π) m.q

section
variable {m : Member Ω T E A B} {P : Measure Ω} {r : ℕ → ℕ} {X : Type} [MeasurableSpace X]
  {μ : Measure X} {π : X → Ω} {Z : X → ℕ → A × Bits}

theorem Coupled.stage (h : Coupled m P r μ π Z) (j : ℕ) : Measurable fun x => Z x j :=
  (measurable_pi_apply j).comp h.mZ

theorem Coupled.past (h : Coupled m P r μ π Z) (hm : m.Ok P) : Measurable fun x j => m.b (Z x j).1 :=
  measurable_pi_iff.2 fun j => hm.b.comp (h.stage j).fst

/-- A subsequence. -/
theorem Coupled.sub (h : Coupled m P r μ π Z) {s : ℕ → ℕ} (hs : StrictMono s) :
    Coupled m P (r ∘ s) μ π (fun x j => Z x (s j)) where
  mπ := h.mπ
  mZ := measurable_pi_iff.2 fun j => h.stage (s j)
  base := h.base
  law j := h.law (s j)
  bits := h.bits.mono fun _ h1 n => hs.tendsto_atTop.eventually (h1 n)
  tests := h.tests.mono fun x h1 n => by
    obtain ⟨c, hc⟩ := h1 n
    exact ⟨c, hs.tendsto_atTop.eventually hc⟩
  neut := h.neut.comp (f := fun p : T × (ℕ → B) => fun j => p.2 (s j))
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (s j)).comp measurable_snd)

/-- A larger space. -/
theorem Coupled.pull (h : Coupled m P r μ π Z) (hm : m.Ok P) {X' : Type} [MeasurableSpace X'] {μ' : Measure X'}
    {Ψ : X' → X} (hΨ : Measurable Ψ) (hμ : μ'.map Ψ = μ) : Coupled m P r μ' (π ∘ Ψ) (Z ∘ Ψ) where
  mπ := h.mπ.comp hΨ
  mZ := h.mZ.comp hΨ
  base := by rw [← h.base, ← hμ, Measure.map_map h.mπ hΨ]
  law j := by rw [← h.law j, ← hμ, Measure.map_map (h.stage j) hΨ]; rfl
  bits := ae_of_ae_map hΨ.aemeasurable (hμ.symm ▸ h.bits)
  tests := ae_of_ae_map hΨ.aemeasurable (hμ.symm ▸ h.tests)
  neut := h.neut.pull hΨ hμ (hm.t.comp h.mπ) (h.past hm) (hm.e.comp h.mπ)

/-- The first N stages may be any others: they are drawn given the tree alone. -/
theorem Coupled.keep [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [StandardBorelSpace A] (h : Coupled m P r μ π Z) (hm : m.Ok P) (N : ℕ) {r' : ℕ → ℕ}
    (hr : ∀ j, N ≤ j → r' j = r j) : ∃ Z' : X × (ℕ → I) → ℕ → A × Bits,
      Coupled m P r' (μ.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) (fun z => π z.1) Z' := by
  have : Nonempty A := (nonempty_of_isProbabilityMeasure P).map (m.a 0)
  have hq := hm.q
  have hs : ∀ j, Measurable fun ω => (m.a (r' j) ω, m.w ω) := fun j => (hm.a _).prodMk hm.w
  choose f hf hfl using fun j => Kernel.exists_measurable_map_eq_unitInterval
    (condDistrib (fun ω => (m.a (r' j) ω, m.w ω)) m.t P)
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hfst : (μ.prod ν).map Prod.fst = μ := by
    have := Measure.map_fst_prod (μ := μ) (ν := ν)
    rwa [measure_univ, one_smul] at this
  have hold := h.pull hm measurable_fst hfst
  have htp : Measurable fun x => m.t (π x) := hm.t.comp h.mπ
  let Z' : X × (ℕ → I) → ℕ → A × Bits := fun z j => if j < N then f j (m.t (π z.1)) (z.2 j) else Z z.1 j
  have hnew : ∀ j, Measurable fun z : X × (ℕ → I) => f j (m.t (π z.1)) (z.2 j) := fun j =>
    (hf j).comp ((htp.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hlate : ∀ z j, N ≤ j → Z' z j = Z z.1 j := fun z j hj => ite_eq_right (not_lt.2 hj)
  refine ⟨Z', hold.mπ, measurable_pi_iff.2 fun j => ?_, hold.base, fun j => ?_, ?_, ?_, ?_⟩
  · by_cases hj : j < N
    · simp only [Z', hj, ite_true]; exact hnew j
    · simp only [Z', hj, ite_false]; exact (h.stage j).comp measurable_fst
  · by_cases hj : j < N
    · have h1 := law_lift (compProd_map_condDistrib hm.t.aemeasurable (hs j).aemeasurable).symm (hf j) (hfl j)
        (ν := μ) htp (by rw [← h.base, Measure.map_map hm.t h.mπ]; rfl)
      have h2 : Measurable fun z : X × I => (m.t (π z.1), f j (m.t (π z.1)) z.2) :=
        (htp.comp measurable_fst).prodMk ((hf j).comp ((htp.comp measurable_fst).prodMk measurable_snd))
      have h3 := congrArg (Measure.map Prod.snd) h1
      rw [← map_eval μ j, Measure.map_map h2 (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)),
        Measure.map_map measurable_snd (h2.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))),
        Measure.map_map measurable_snd (hm.t.prodMk (hs j))] at h3
      refine Eq.trans ?_ h3
      congr 1
      funext z
      simp [Z', hj]
    · rw [hr j (not_lt.1 hj), ← hold.law j]
      congr 1
      funext z
      simp [Z', hj]
  · filter_upwards [hold.bits] with z hz n
    filter_upwards [hz n, eventually_ge_atTop N] with j h1 h2
    rw [hlate z j h2]; exact h1
  · filter_upwards [hold.tests] with z hz n
    obtain ⟨c, hc⟩ := hz n
    refine ⟨c, ?_⟩
    filter_upwards [hc, eventually_ge_atTop N] with j h1 h2
    rw [hlate z j h2, hr j h2]; exact h1
  · let F : (T × (ℕ → B)) × (ℕ → I) → ℕ → B := fun p j =>
      if j < N then m.b (f j p.1.1 (p.2 j)).1 else p.1.2 j
    have hF : Measurable F := measurable_pi_iff.2 fun j => by
      by_cases hj : j < N
      · simp only [F, hj, ite_true]
        exact hm.b.comp ((hf j).comp
          (measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).fst
      · simp only [F, hj, ite_false]; exact (measurable_pi_apply j).comp (measurable_fst.snd)
    have h1 := h.neut.noise (ν := ν) htp (h.past hm) (hm.e.comp h.mπ) hF
    have h2 : (fun z : X × (ℕ → I) => F (((m.t ∘ π) z.1, fun j => m.b (Z z.1 j).1), z.2)) =
        fun z j => m.b (Z' z j).1 := by
      funext z j
      by_cases hj : j < N <;> simp [F, Z', hj]
    change Neut _ _ (fun z j => m.b (Z' z j).1) _ _
    rw [← h2]; exact h1

end

/-- Coupled on some space. -/
def Couples (m : Member Ω T E A B) (P : Measure Ω) (r : ℕ → ℕ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (π : X → Ω) (Z : X → ℕ → A × Bits),
    IsProbabilityMeasure μ ∧ Coupled m P r μ π Z

theorem exists_couples [StandardBorelSpace T] [StandardBorelSpace E] [StandardBorelSpace A] [StandardBorelSpace B]
    {m : Member Ω T E A B} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m.Ok P) (φ : ℕ → ℕ) :
    ∃ r, StrictMono r ∧ Couples m P (φ ∘ r) := by
  have := hm.q
  have hb : ∀ j, Measurable fun ω => m.b (m.a j ω) := fun j => hm.b.comp (hm.a j)
  have h1 := hm.neut.comp (f := fun p : T × (ℕ → B) => fun j => p.2 (φ j))
    (measurable_pi_iff.2 fun j => (measurable_pi_apply (φ j)).comp measurable_snd)
  obtain ⟨r, hr, Q, hQ, a1, -, a3, a4, a5, a6⟩ := neutral_coupling P hm.t hm.e (fun j => hm.a (φ j)) hm.b
    ((neut_iff hm.t (measurable_pi_iff.2 fun j => hb (φ j)) hm.e).1 h1) hm.w (fun j => hm.v (φ j))
  refine ⟨r, hr, _, _, Q, Prod.fst, Prod.snd, hQ, measurable_fst, measurable_snd, a1, a3, a4, a5, ?_⟩
  exact (neut_iff (hm.t.comp measurable_fst) (measurable_pi_iff.2 fun j =>
    hm.b.comp ((measurable_pi_apply j).comp measurable_snd).fst) (hm.e.comp measurable_fst)).2 a6

end CriticalFK.P1600
