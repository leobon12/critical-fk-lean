import CriticalFK.P1758Swap
import CriticalFK.P1758Split

/-! P1758: the pool made from densities over a hidden index; the two densities are jointly measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758

section Hidden
variable {U X V K : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace V]

/-- The index k is there and no other one. -/
def Only (R : U → K → Prop) (u : U) (k : K) : Prop := R u k ∧ ∀ l l', R u l → R u l' → l = l'

/-- Density of the pool: d at the hidden index, one if there is none. -/
def hiddenDensity (φ : U → X) (R : U → K → Prop) (d : X → K → V → ℝ≥0∞) (u : U) (v : V) : ℝ≥0∞ :=
  mix (Only R u) fun k => d (φ u) k v

variable {φ : U → X} {R : U → K → Prop} {d : X → K → V → ℝ≥0∞}

theorem hidden_none {u : U} (h : ∀ k, ¬ R u k) : hiddenDensity φ R d u = fun _ => 1 :=
  funext fun _ => mix_none (fun k hk => h k hk.1) _

theorem hidden_one {u : U} {k : K} (h : R u k) (hu : ∀ l l', R u l → R u l' → l = l') :
    hiddenDensity φ R d u = d (φ u) k := funext fun _ => mix_one ⟨h,hu⟩ (fun _ hl => hu _ _ hl.1 h) _

variable [Countable K]

theorem only_measurable (hR : ∀ k, MeasurableSet {u | R u k}) (k : K) : MeasurableSet {u | Only R u k} := by
  have : {u | Only R u k} = {u | R u k} ∩ ⋂ l, ⋂ l', {u | R u l ∧ R u l' → l = l'} := by
    ext u; simp [Only, and_imp]
  rw [this]
  exact (hR k).inter (.iInter fun l => .iInter fun l' => ((hR l).inter (hR l')).imp (.const _))

theorem hidden_measurable (hφ : Measurable φ) (hR : ∀ k, MeasurableSet {u | R u k})
    (hd : ∀ k, Measurable fun p : X × V => d p.1 k p.2) : Measurable (Function.uncurry (hiddenDensity φ R d)) :=
  mix_measurable (Y := U × V) (R := fun p => Only R p.1) (d := fun p k => d (φ p.1) k p.2)
    (fun k => measurable_fst (only_measurable hR k))
    fun k => (hd k).comp ((hφ.comp measurable_fst).prodMk measurable_snd)

theorem hidden_int (π : Measure V) [IsProbabilityMeasure π] (h1 : ∀ u k, R u k → ∫⁻ v, d (φ u) k v ∂π = 1) (u : U) :
    ∫⁻ v, hiddenDensity φ R d u v ∂π = 1 := by
  by_cases h : ∃ k, Only R u k
  · obtain ⟨k,hk⟩ := h
    rw [hidden_one hk.1 hk.2]; exact h1 u k hk.1
  · push Not at h
    rw [show hiddenDensity φ R d u = fun _ => 1 from funext fun _ => mix_none h _]
    simp

theorem hidden_free (ν : Measure U) [IsProbabilityMeasure ν] (π : Measure V) [IsProbabilityMeasure π]
    (hφ : Measurable φ) (hR : ∀ k, MeasurableSet {u | R u k}) (hd : ∀ k, Measurable fun p : X × V => d p.1 k p.2)
    (h1 : ∀ u k, R u k → ∫⁻ v, d (φ u) k v ∂π = 1) (hu : ∀ᵐ u ∂ν, ∀ l l', R u l → R u l' → l = l')
    {w : X → K → ℝ≥0∞} (hw : ∀ k, Measurable fun x => w x k)
    (hc : ∀ k (A : Set X), MeasurableSet A → ν (φ ⁻¹' A ∩ {u | R u k}) = ∫⁻ x in A, w x k ∂ν.map φ)
    (hs : ∀ᵐ v ∂π, ∀ x, ∑' k, w x k * d x k v = ∑' k, w x k) :
    (ν ⊗ₘ poolKernel π (hiddenDensity φ R d)).map (fun r => (φ r.1,r.2)) = (ν.map φ).prod π := by
  refine pool_free ν π hφ (hidden_measurable hφ hR hd) (hidden_int π h1) (hs.mono fun v hv A hA => ?_)
  refine swap ν hφ (only_measurable hR) (fun u k l hk hl => hk.2 k l hk.1 hl.1) hw
    (fun k => (hd k).comp (measurable_id.prodMk measurable_const)) (fun k B hB => ?_) (ae_of_all _ hv) hA
  rw [← hc k B hB]
  exact measure_congr (hu.mono fun u h => propext (and_congr Iff.rfl (and_iff_left h)))

end Hidden

/-! ### Measurability of the densities -/
variable {X : Type*} [MeasurableSpace X] (g : Shape) {m : X → ℕ → ℝ} (hm : ∀ j, Measurable fun x => m x j)
include hm

theorem mass_measurable (i j : ℕ) : Measurable fun x => mass g i (m x) j :=
  Measurable.ite (measurableSet_lt measurable_const (hm j))
    ((weight_measurable g).comp ((hm j).div_const _)).ennreal_ofReal measurable_const

theorem chance_measurable (i j : ℕ) : Measurable fun x => chance g i (m x) j :=
  (mass_measurable g hm i j).div (Measurable.tsum fun k => mass_measurable g hm i k)

theorem nice_measurable : MeasurableSet {x | Nice g (m x)} := by
  have h1 : MeasurableSet {x | ∑' k, mass g 0 (m x) k = ∞} :=
    (Measurable.tsum fun k => mass_measurable g hm 0 k) (measurableSet_singleton _)
  have : {x | Nice g (m x)} = {x | ∑' k, mass g 0 (m x) k = ∞}ᶜ ∩
      ⋃ r, {x | 0 < m x r} ∩ ⋂ j, {x | m x j ≤ m x r} := by ext; simp [Nice]
  rw [this]
  exact h1.compl.inter (.iUnion fun r => (measurableSet_lt measurable_const (hm r)).inter
    (.iInter fun j => measurableSet_le (hm j) (hm r)))

theorem share_measurable (i : ℕ) : Measurable fun x => share g (m x) i := by
  have h : Measurable fun x => bound g (m x) := measurable_const.add
    (.iSup fun i => .iSup fun j => (chance_measurable g hm i j).div (chance_measurable g hm 0 j))
  exact (h.const_mul 2).inv.const_mul _

theorem rest_measurable (j : ℕ) : Measurable fun x => rest g (m x) j :=
  (chance_measurable g hm 0 j).sub
    (Measurable.tsum fun i => (share_measurable g hm i).mul (chance_measurable g hm i j))

omit hm in
theorem term_measurable {w : X → ℕ → ℝ≥0∞} (hw : ∀ n, Measurable fun x => w x n) {u : X → ℝ} (hu : Measurable u) (n : ℕ) :
    Measurable fun x => if pick (w x) (u x) = n then (1:ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_eq_fun (pick_measurable hw hu) measurable_const) measurable_const measurable_const

theorem shellDensity_measurable (i j : ℕ) {u : X → ℝ} (hu : Measurable u) :
    Measurable fun x => shellDensity g i (m x) j (u x) :=
  (term_measurable (chance_measurable g hm i) hu j).div (chance_measurable g hm i j)

theorem protoDensity_measurable (j : ℕ) {u : X → ℝ} (hu : Measurable u) :
    Measurable fun x => protoDensity g (m x) j (u x) :=
  ((Measurable.tsum fun i => (share_measurable g hm i).mul (term_measurable (chance_measurable g hm i) hu j)).add
    ((Measurable.tsum fun k => rest_measurable g hm k).mul (term_measurable (rest_measurable g hm) hu j))).div
    (chance_measurable g hm 0 j)

end CriticalFK.P1758
