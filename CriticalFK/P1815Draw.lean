import CriticalFK.P1815Object

/-! P1815, part 5: **all seeds of one exploration are independent and uniform**, for a fixed base (`draw_free`). The seeds j have a place `pos j` = (window, level) and a user `cls j`: the source or the target
list of an object n, the root point, or nobody. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815

/-- Who uses a seed. -/
inductive User
  | none
  | root
  | src (n : ℕ)
  | tgt (n : ℕ)

def User.num : User → ℕ
  | .src n => n
  | .tgt n => n
  | _ => 0
def User.isNone : User → Prop | .none => True | _ => False
def User.isRoot : User → Prop | .root => True | _ => False
def User.isSrc : User → Prop | .src _ => True | _ => False
def User.isTgt : User → Prop | .tgt _ => True | _ => False

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {I J : Type} {A : I → ℕ → Set S} (G : Grid A) (e₀ : S)
variable (T : ∀ i k, TBlock e₀ (prev (A i) k)) (P : ∀ i k, SBlock e₀ (prev (A i) k))

/-- Sources and target lists on the sphere, and the root point. -/
abbrev Pts (S : Type) := (ℕ → S × (ℕ → S)) × S

/-- Law of the seed with the user c at the place (i,k). ν n: length of the object n; νr: length for the root point. -/
def slaw (ν : ℕ → Measure S) (νr : Measure S) (p : I × ℕ) (ω : Pts S) : User → Measure ℝ
  | .none => lam
  | .root => plaw e₀ P νr p.1 p.2 ω.2
  | .src n => plaw e₀ P (ν n) p.1 p.2 (ω.1 n).1
  | .tgt n => tlaw e₀ T (ν n) p.1 p.2 (code (ω.1 n).2)

/-- Every user has length at the places where it uses seeds, and one seed for each place. -/
structure Uses (A : I → ℕ → Set S) (ν : ℕ → Measure S) (νr : Measure S) (pos : J → I × ℕ) (cls : J → User) : Prop where
  root : ∀ j, cls j = .root → νr (A (pos j).1 (pos j).2) ≠ 0
  src : ∀ j n, cls j = .src n → ν n (A (pos j).1 (pos j).2) ≠ 0
  tgt : ∀ j n, cls j = .tgt n → ν n (A (pos j).1 (pos j).2) ≠ 0
  one : ∀ j j', cls j = cls j' → cls j ≠ .none → pos j = pos j' → j = j'

/-- Independent sources, target lists and root point; σ n and σr are the uniform laws wherever there is length. -/
structure Ends (ν : ℕ → Measure S) (νr : Measure S) (W : Measure (Pts S)) : Prop where
  ex : ∃ (σ : ℕ → Measure S) (τ : ℕ → Measure (ℕ → S)) (σr : Measure S), (∀ n, IsProbabilityMeasure (σ n)) ∧ (∀ n, IsProbabilityMeasure (τ n)) ∧ IsProbabilityMeasure σr ∧
    W = (Measure.infinitePi fun n => (σ n).prod (τ n)).prod σr ∧ (∀ n, ν n univ ≠ 0 → σ n = nrm e₀ (ν n) ∧ τ n = Measure.infinitePi fun _ : ℕ => nrm e₀ (ν n)) ∧
    (νr univ ≠ 0 → σr = nrm e₀ νr)

variable {ν : ℕ → Measure S} {νr : Measure S} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure νr] {pos : J → I × ℕ} {cls : J → User}

theorem prod_split (F : Finset J) (φ : J → ℝ≥0∞) : ∏ j ∈ F, φ j =
    (∏ j ∈ F with (cls j).isNone, φ j) * (∏ j ∈ F with (cls j).isRoot, φ j) * ((∏ j ∈ F with (cls j).isSrc, φ j) * ∏ j ∈ F with (cls j).isTgt, φ j) := by
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h : cls j <;> simp [User.isNone, User.isRoot, User.isSrc, User.isTgt]

theorem src_num {c : User} (h : c.isSrc) : c = .src c.num := by cases c <;> simp_all [User.isSrc, User.num]
theorem tgt_num {c : User} (h : c.isTgt) : c = .tgt c.num := by cases c <;> simp_all [User.isTgt, User.num]
theorem root_eq {c : User} (h : c.isRoot) : c = .root := by cases c <;> simp_all [User.isRoot]
theorem none_eq {c : User} (h : c.isNone) : c = .none := by cases c <;> simp_all [User.isNone]

theorem lintegral_prod_mul' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {η : Measure Y} [SFinite μ] [SFinite η] {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : ∫⁻ z, f z.1 * g z.2 ∂μ.prod η = (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂η := lintegral_prod_mul hf.aemeasurable hg.aemeasurable

include G in
theorem draw_free (H : Uses A ν νr pos cls) {W : Measure (Pts S)} (hW : Ends e₀ ν νr W) {C : J → Set ℝ} (hC : ∀ j, MeasurableSet (C j)) (F : Finset J) :
    ∫⁻ ω, ∏ j ∈ F, slaw e₀ T P ν νr (pos j) ω (cls j) (C j) ∂W = ∏ j ∈ F, lam (C j) := by
  obtain ⟨σ,τ,σr,iσ,iτ,iσr,rfl,h1,h2⟩ := hW.ex
  let Fs : ℕ → Finset J := fun n => {j ∈ {j ∈ F | (cls j).isSrc} | (cls j).num = n}
  let Ft : ℕ → Finset J := fun n => {j ∈ {j ∈ F | (cls j).isTgt} | (cls j).num = n}
  let N : Finset ℕ := F.image fun j => (cls j).num
  have eFs : ∀ {n j}, j ∈ Fs n → cls j = .src n := fun {n j} hj => by
    obtain ⟨h3,h4⟩ := Finset.mem_filter.1 hj
    rw [src_num (Finset.mem_filter.1 h3).2, h4]
  have eFt : ∀ {n j}, j ∈ Ft n → cls j = .tgt n := fun {n j} hj => by
    obtain ⟨h3,h4⟩ := Finset.mem_filter.1 hj
    rw [tgt_num (Finset.mem_filter.1 h3).2, h4]
  have fib : ∀ (φ : J → ℝ≥0∞), (∏ j ∈ F with (cls j).isSrc, φ j) * ∏ j ∈ F with (cls j).isTgt, φ j = ∏ n ∈ N, (∏ j ∈ Fs n, φ j) * ∏ j ∈ Ft n, φ j := fun φ => by
    rw [Finset.prod_mul_distrib, Finset.prod_fiberwise_of_maps_to fun j hj => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hj).1,
      Finset.prod_fiberwise_of_maps_to fun j hj => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hj).1]
  let c : ℝ≥0∞ := ∏ j ∈ F with (cls j).isNone, lam (C j)
  let Rt : S → ℝ≥0∞ := fun x => ∏ j ∈ F with (cls j).isRoot, plaw e₀ P νr (pos j).1 (pos j).2 x (C j)
  let Sc : ℕ → S → ℝ≥0∞ := fun n x => ∏ j ∈ Fs n, plaw e₀ P (ν n) (pos j).1 (pos j).2 x (C j)
  let Tg : ℕ → (ℕ → S) → ℝ≥0∞ := fun n x => ∏ j ∈ Ft n, tlaw e₀ T (ν n) (pos j).1 (pos j).2 (code x) (C j)
  have mRt : Measurable Rt := Finset.measurable_prod _ fun j _ => plaw_meas G e₀ P νr _ _ (hC j)
  have mSc : ∀ n, Measurable (Sc n) := fun n => Finset.measurable_prod _ fun j _ => plaw_meas G e₀ P (ν n) _ _ (hC j)
  have mTg : ∀ n, Measurable (Tg n) := fun n => Finset.measurable_prod _ fun j _ => (tlaw_meas G e₀ T (ν n) _ _ (hC j)).comp code_meas
  let Φ : ℕ → S × (ℕ → S) → ℝ≥0∞ := fun n z => Sc n z.1 * Tg n z.2
  have mΦ : ∀ n, Measurable (Φ n) := fun n => ((mSc n).comp measurable_fst).mul ((mTg n).comp measurable_snd)
  have e1 : ∀ ω : Pts S, ∏ j ∈ F, slaw e₀ T P ν νr (pos j) ω (cls j) (C j) = c * ((∏ n ∈ N, Φ n (ω.1 n)) * Rt ω.2) := fun ω => by
    rw [prod_split (cls := cls), fib]
    have a1 : ∏ j ∈ F with (cls j).isNone, slaw e₀ T P ν νr (pos j) ω (cls j) (C j) = c := Finset.prod_congr rfl fun j hj => by
      rw [none_eq (Finset.mem_filter.1 hj).2]; rfl
    have a2 : ∏ j ∈ F with (cls j).isRoot, slaw e₀ T P ν νr (pos j) ω (cls j) (C j) = Rt ω.2 := Finset.prod_congr rfl fun j hj => by
      rw [root_eq (Finset.mem_filter.1 hj).2]; rfl
    have a3 : ∏ n ∈ N, (∏ j ∈ Fs n, slaw e₀ T P ν νr (pos j) ω (cls j) (C j)) * ∏ j ∈ Ft n, slaw e₀ T P ν νr (pos j) ω (cls j) (C j) = ∏ n ∈ N, Φ n (ω.1 n) :=
      Finset.prod_congr rfl fun n _ => congrArg₂ _ (Finset.prod_congr rfl fun j hj => by rw [eFs hj]; rfl) (Finset.prod_congr rfl fun j hj => by rw [eFt hj]; rfl)
    rw [a1, a2, a3]; ring
  have mN : Measurable fun w : ℕ → S × (ℕ → S) => ∏ n ∈ N, Φ n (w n) := Finset.measurable_prod _ fun n _ => (mΦ n).comp (measurable_pi_apply n)
  have i1 : ∀ n, IsProbabilityMeasure ((σ n).prod (τ n)) := fun n => inferInstance
  have pos_univ : ∀ {μ : Measure S} {B : Set S}, μ B ≠ 0 → μ univ ≠ 0 := fun h h' => h (measure_mono_null (subset_univ _) h')
  -- the root point
  have r1 : ∫⁻ x, Rt x ∂σr = ∏ j ∈ F with (cls j).isRoot, lam (C j) := by
    rcases (F.filter fun j => (cls j).isRoot).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
    · simp only [Rt, h0, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
    · have hc : ∀ j ∈ F.filter fun j => (cls j).isRoot, cls j = .root := fun j hj => root_eq (Finset.mem_filter.1 hj).2
      rw [h2 (pos_univ (H.root j (hc j hj)))]
      exact point_free G e₀ P pos hC _ (fun a ha b hb hab => H.one a b ((hc a ha).trans (hc b hb).symm) (by rw [hc a ha]; simp) hab) fun j hj => H.root j (hc j hj)
  -- one object
  have r2 : ∀ n, ∫⁻ z, Φ n z ∂(σ n).prod (τ n) = (∏ j ∈ Fs n, lam (C j)) * ∏ j ∈ Ft n, lam (C j) := fun n => by
    rw [lintegral_prod_mul' (mSc n) (mTg n)]
    congr 1
    · rcases (Fs n).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
      · simp only [Sc, h0, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
      · rw [(h1 n (pos_univ (H.src j n (eFs hj)))).1]
        exact point_free G e₀ P pos hC _ (fun a ha b hb hab => H.one a b ((eFs ha).trans (eFs hb).symm) (by rw [eFs ha]; simp) hab) fun j hj => H.src j n (eFs hj)
    · rcases (Ft n).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
      · simp only [Tg, h0, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
      · rw [(h1 n (pos_univ (H.tgt j n (eFt hj)))).2]
        have := list_free G e₀ T (ν := ν n) pos hC (Ft n) (fun a ha b hb hab => H.one a b ((eFt ha).trans (eFt hb).symm) (by rw [eFt ha]; simp) hab) fun j hj => H.tgt j n (eFt hj)
        rw [← this]
        unfold lists
        rw [lintegral_map (Finset.measurable_prod _ fun j _ => tlaw_meas G e₀ T (ν n) _ _ (hC j)) code_meas]
  have r3 : ∫⁻ w, ∏ n ∈ N, Φ n (w n) ∂Measure.infinitePi (fun n => (σ n).prod (τ n)) = ∏ n ∈ N, ∫⁻ z, Φ n z ∂(σ n).prod (τ n) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun N (fun n (w : ℕ → S × (ℕ → S)) => Φ n (w n)) (iIndepFun_infinitePi (X := fun n z => Φ n z) mΦ)
      fun n => (mΦ n).comp (measurable_pi_apply n)]
    exact Finset.prod_congr rfl fun n _ => (measurePreserving_eval_infinitePi (fun n => (σ n).prod (τ n)) n).lintegral_comp (mΦ n)
  have mAll : Measurable fun ω : Pts S => (∏ n ∈ N, Φ n (ω.1 n)) * Rt ω.2 := (mN.comp measurable_fst).mul (mRt.comp measurable_snd)
  rw [lintegral_congr e1, lintegral_const_mul _ mAll, lintegral_prod_mul' mN mRt, r1, r3,
    Finset.prod_congr rfl fun n _ => r2 n, prod_split (cls := cls) F, fib]
  ring

end CriticalFK.P1815
#print axioms CriticalFK.P1815.draw_free
