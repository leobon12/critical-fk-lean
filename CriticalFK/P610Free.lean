import CriticalFK.P610End
import CriticalFK.P610Kernel
import CriticalFK.P610Transport

/-! P610: the conditional marked-cell identity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem cell_lengths_transfer (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    {P : ℝ × ℝ → Prop} (hp : ∀ᵐ q ∂rho 2, P q) :
    ∀ᵐ x ∂duoLaw, ∀ v, mc s σ x = some v → P (sideLens 2 v.2.1) := by
  have ha : Act (σ.length + 1) (s, false, σ) := by simp [Act, hσ]
  have H := (levs c1 c2 (Nat.succ_ne_zero σ.length)).av' ha hp
  filter_upwards [H] with x hx v hv
  exact hx v.2 (by simp only [RR, mv0, Bool.false_eq_true, ite_false, hv, Option.map_some])

theorem level_eq (s : Side) (n : ℕ) (x : Duo) :
    S49.Reader.level s n x = zeroLevel (cellValue s n) x := rfl

def pathWeight (s : Side) (σ : List ℕ) (S : Finset (ℕ × Side × ℕ))
    (F : ℕ × Side × ℕ → ℝ × Option Duo → ℝ≥0∞) (x : Duo) : ℝ≥0∞ :=
  ∏ i ∈ S, (off s σ i x).elim 1 (F i)

theorem measurable_pathWeight (s : Side) (σ : List ℕ) (S : Finset (ℕ × Side × ℕ))
    {F : ℕ × Side × ℕ → ℝ × Option Duo → ℝ≥0∞} (mF : ∀ i, Measurable (F i)) :
    Measurable (pathWeight s σ S F) := Finset.measurable_fun_prod _ fun i _ =>
      (S04J0.measurable_elim 1 (mF i)).comp (measurable_off s σ i)

def cellTest (v : ℝ) (j : S49.MDuo → ℝ≥0∞) (o : Option Duo) : ℝ≥0∞ :=
  o.elim 0 (fun x => areaMean j (zeroLevel v x))

theorem measurable_cellTest (v : ℝ) {j : S49.MDuo → ℝ≥0∞} (mj : Measurable j) :
    Measurable (cellTest v j) :=
  S04J0.measurable_elim 0 ((measurable_areaMean mj).comp (measurable_zeroLevel v))

theorem unmarked_identity (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    (S : Finset (ℕ × Side × ℕ)) {F : ℕ × Side × ℕ → ℝ × Option Duo → ℝ≥0∞}
    (mF : ∀ i, Measurable (F i)) {G : ℝ × ℝ → ℝ≥0∞} (mG : Measurable G)
    {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g)
    (hi : ∀ x u (a : ℝ), 0 < a → g (S49.dilDuo a x, u / a) = g (x, u)) :
    ∫⁻ x, pathWeight s σ S F x * (mc s σ x).elim 0
      (fun v => areaMean (withLengths G g) (S49.Reader.level s σ.length v.2)) ∂duoLaw =
    ∫⁻ x, pathWeight s σ S F x * (mc s σ x).elim 0
      (fun v => areaMean (withLengths G (refreshVersion g)) (S49.Reader.level s σ.length v.2)) ∂duoLaw := by
  obtain ⟨b⟩ := end_exists c1 c2 s hσ
  let v := cellValue s σ.length
  let W : b.D → ℝ≥0∞ := fun d => ∏ i ∈ S, (b.read i d).elim 1 (F i)
  have mW : Measurable W := Finset.measurable_fun_prod _ fun i _ =>
    (S04J0.measurable_elim 1 (mF i)).comp (b.mread i)
  have eW : ∀ x, W (b.data x) = pathWeight s σ S F x := fun x =>
    Finset.prod_congr rfl fun i _ => congrArg (fun o => o.elim 1 (F i)) (b.eread x i)
  have key : ∀ {j : S49.MDuo → ℝ≥0∞}, Measurable j →
      ∫⁻ x, pathWeight s σ S F x * (mc s σ x).elim 0
        (fun p => areaMean j (S49.Reader.level s σ.length p.2)) ∂duoLaw =
      ∫⁻ x, W (b.data x) * ∫⁻ y, cellTest v j y
        ∂ko 2 (heights v v) (b.lp (b.data x)) ∂duoLaw := by
    intro j mj
    have H := b.ci {()} (fun _ => cellTest v j) W mW (fun _ => measurable_cellTest v mj)
    simp only [P467.Test, Finset.prod_singleton] at H
    refine (lintegral_congr fun x => ?_).trans H
    rw [eW]
    congr 1
    cases mc s σ x <;> rfl
  rw [key (measurable_withLengths mG mg), key (measurable_withLengths mG (measurable_refreshVersion mg))]
  apply lintegral_congr_ae
  filter_upwards [cell_lengths_transfer c1 c2 s hσ (cell_kernel_identity v mg hi G)] with x hx
  congr 1
  rw [b.elp]
  cases he : mc s σ x with
  | none =>
    simp only [Option.map_none]
    rw [ko_none 2 (heights v v) (measurable_cellTest v (measurable_withLengths mG mg)),
      ko_none 2 (heights v v) (measurable_cellTest v (measurable_withLengths mG (measurable_refreshVersion mg)))]
    rfl
  | some p =>
    simp only [Option.map_some]
    rw [ko_some 2 (heights v v) (measurable_cellTest v (measurable_withLengths mG mg)),
      ko_some 2 (heights v v) (measurable_cellTest v (measurable_withLengths mG (measurable_refreshVersion mg)))]
    exact hx p he

theorem marked_path_integral (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    (S : Finset (ℕ × Side × ℕ)) {F : ℕ × Side × ℕ → ℝ × Option Duo → ℝ≥0∞}
    (mF : ∀ i, Measurable (F i)) {j : S49.MDuo → ℝ≥0∞} (mj : Measurable j) :
    ∫⁻ p in S49.At s σ, (∏ i ∈ S, (S49.offPath s σ p.1 i).elim 1 (F i)) * j (S49.content s σ p) ∂S49.markedLaw =
      ∫⁻ x, pathWeight s σ S F x * (mc s σ x).elim 0
        (fun v => areaMean j (S49.Reader.level s σ.length v.2)) ∂duoLaw := by
  have hr : ∀ᵐ x ∂duoLaw, ∀ s, NodeOK s 0 x := ae_all_iff.2 (root_ok c1)
  have he := marked_fst_ae ((tree_ok c1 c2).and hr)
  refine (lintegral_congr_ae ?_).trans
    (marked_cell_integral c1 c2 s hσ (measurable_pathWeight s σ S mF) mj)
  filter_upwards [ae_restrict_of_ae he] with p hp
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg (fun o => o.elim 1 (F i)) (off_eq hp.1 hp.2 s σ i)

theorem marked_cell_quadrant (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    ∀ᵐ p ∂S49.markedLaw.restrict (S49.At s σ), sideLens 2 (S49.content s σ p).1.1 ∈ quadrant := by
  have hq := cell_lengths_transfer c1 c2 s hσ ((ae_ms (Or.inl rfl : W23 2)).mono fun q h => h.1)
  have he := marked_fst_ae ((tree_ok c1 c2).and hq)
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem₀ (free_measurable c1 c2 s hσ).1] with p hp ha
  obtain ⟨v, hv, hu⟩ := ha
  have hm : mc s σ p.1 = some (nd v) := by rw [← cell_mc hp.1 s hσ, hv]; rfl
  have H := hp.2 (nd v) hm
  simpa only [content_fiber hv, S49.Reader.level, Prod.fst, nd, Prod.snd] using H

end CriticalFK.P610

#print axioms CriticalFK.P610.unmarked_identity
