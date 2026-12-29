import CriticalFK.P220DepthBounds
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Nat

/-! Finite arrays modulo even shifts: the algebraic part of p. 100.
The cost kernel must be common across samples. Its geometric identification
is a separate obligation; it is not inferred from an equality of minima. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P220

theorem finite_range_of_same_fibers {σ α β : Type*} (code : σ → α) (f : σ → β)
    (hc : (range code).Finite) (hf : ∀ s t, code s = code t → f s = f t) :
    (range f).Finite := by
  letI : Finite (range code) := hc.to_subtype
  let g : range code → β := fun c => f (Classical.choose c.property)
  apply (finite_range g).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨⟨code s, mem_range_self s⟩, ?_⟩
  exact hf _ s (Classical.choose_spec (show code s ∈ range code from mem_range_self s))

def evenOrigin (n : ℕ) : ℕ := 2 * (n / 2)

theorem evenOrigin_even (n : ℕ) : Even ((evenOrigin n : ℕ) : ℤ) := by
  exact ⟨(n / 2 : ℕ), by simp [evenOrigin, two_mul]⟩

theorem finite_normalized_entries {σ ι : Type*} (a : σ → ι → ℕ) (i₀ : ι)
    (h : (range (fun s i => (a s i : ℤ) - a s i₀)).Finite) :
    (range (fun s i => (a s i : ℤ) - evenOrigin (a s i₀))).Finite := by
  have hmod : (range (fun s => a s i₀ % 2)).Finite :=
    (finite_Iio 2).subset (by rintro _ ⟨s, rfl⟩; exact Nat.mod_lt _ (by decide))
  apply ((h.prod hmod).image (fun p : (ι → ℤ) × ℕ => fun i => p.1 i + p.2)).subset
  rintro _ ⟨s, rfl⟩
  refine ⟨(fun i => (a s i : ℤ) - a s i₀, a s i₀ % 2),
    ⟨mem_range_self s, mem_range_self s⟩, ?_⟩
  funext i
  have hn := Nat.mod_add_div (a s i₀) 2
  dsimp [evenOrigin]
  omega

def minPlus {ι W : Type*} (a : ι → ℕ) (cost : ι → W → ℕ∞) (w : W) : ℕ∞ :=
  ⨅ i, (a i : ℕ∞) + cost i w

theorem minPlus_finite {ι W : Type*} [Nonempty ι] (a b : ι → ℕ)
    (cost : ι → W → ℕ∞) (w : W) (h : minPlus a cost w < ⊤) :
    minPlus b cost w < ⊤ := by
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf (fun i => (a i : ℕ∞) + cost i w)
  have hcost : cost i w < ⊤ :=
    (le_add_left le_rfl).trans_lt (hi.le.trans_lt h)
  exact (iInf_le _ i).trans_lt (by simpa using hcost)

theorem minPlus_balanced {ι W : Type*} (a b : ι → ℕ) (m n : ℕ)
    (cost : ι → W → ℕ∞) (h : ∀ i, (a i : ℤ) - m = (b i : ℤ) - n) (w : W) :
    minPlus a cost w + n = minPlus b cost w + m := by
  simp only [minPlus, ENat.iInf_add]
  apply iInf_congr
  intro i
  have hn : a i + n = b i + m := by have := h i; omega
  calc
    (a i : ℕ∞) + cost i w + n = ((a i + n : ℕ) : ℕ∞) + cost i w := by
      simp [Nat.cast_add, add_comm, add_left_comm, add_assoc]
    _ = ((b i + m : ℕ) : ℕ∞) + cost i w := by rw [hn]
    _ = _ := by simp [Nat.cast_add, add_comm, add_left_comm, add_assoc]

theorem minPlus_normalized {ι W : Type*} (a b : ι → ℕ) (m n : ℕ)
    (cost : ι → W → ℕ∞) (h : ∀ i, (a i : ℤ) - m = (b i : ℤ) - n) (w : W)
    (ha : minPlus a cost w < ⊤) (hb : minPlus b cost w < ⊤) :
    ((minPlus a cost w).toNat : ℤ) - m = ((minPlus b cost w).toNat : ℤ) - n := by
  have he := congrArg ENat.toNat (minPlus_balanced a b m n cost h w)
  rw [ENat.toNat_add ha.ne (by simp), ENat.toNat_add hb.ne (by simp)] at he
  simp only [ENat.toNat_natCast] at he
  omega

/-- Finitely many difference profiles and a common cost kernel imply one
finite set of complete protected arrays, with an even origin for each sample.
The mask removes every point where the reference minimum is infinite. -/
theorem finite_minPlus_arrays {σ ι W : Type*} (s₀ : σ) (i₀ : ι)
    (a : σ → ι → ℕ) (cost : ι → W → ℕ∞) (P : W → Prop)
    (hfinite : (range (fun s i => (a s i : ℤ) - a s i₀)).Finite)
    (hprotected : ∀ w, P w → minPlus (a s₀) cost w < ⊤) :
    ∃ origins : σ → ℤ, (∀ s, Even (origins s)) ∧
      (range (fun s => fun w => if P w then
        ((minPlus (a s) cost w).toNat : ℤ) - origins s else 0)).Finite := by
  letI : Nonempty ι := ⟨i₀⟩
  refine ⟨fun s => evenOrigin (a s i₀), fun s => evenOrigin_even _, ?_⟩
  apply finite_range_of_same_fibers
    (fun s i => (a s i : ℤ) - evenOrigin (a s i₀)) _
    (finite_normalized_entries a i₀ hfinite)
  intro s t hst
  funext w
  by_cases hp : P w
  · simp only [if_pos hp]
    exact minPlus_normalized _ _ _ _ cost (fun i => congrFun hst i) w
      (minPlus_finite _ _ cost w (hprotected w hp))
      (minPlus_finite _ _ cost w (hprotected w hp))
  · simp only [if_neg hp]

end CriticalFK.P220
