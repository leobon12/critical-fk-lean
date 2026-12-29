import CriticalFK.P488Fill
import CriticalFK.P488Volume

/-! P488: **the outside of the hole at one level**: perimeter of the filled disk, and its volume is the volume of the filling
plus a number which does not depend on the filling. -/
noncomputable section
open Set
open scoped BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

/-- The volume is read from the word and the pieces. -/
lemma fits_vol {k : ℕ} {q : Word} {f : ℕ → FDisk} {x : FDisk} (h : Fits k q f x) :
    vol x.1 = ∑ i ∈ Finset.range (q.2.length + 1), vol (f i).1 + (q.2.map stepVol).sum := by
  obtain ⟨-, l, hl, hk⟩ := h
  have h1 : vol x.1 = _ := run_vol hl.2.2.1
  have hlen := run_length hl.2.2.1
  rw [h1]
  congr 1
  have e : (l.map fun P => vol P.filling) = List.ofFn fun i : Fin (q.2.length + 1) => vol (f i).1 := by
    refine List.ext_getElem (by simp [hlen]) fun i h2 h3 => ?_
    have hi : i < l.length := by simpa using h2
    have h4 : (kid x l i).1 = l[i].filling := by simp [kid, List.getElem?_eq_getElem hi]
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← h4, hk i (hlen ▸ hi)]
  rw [e, List.sum_ofFn, Finset.sum_range]

variable {Ω : Type} [MeasurableSpace Ω] {s : ℕ → State → ℕ} {pick : S07.CornerPath → Option ℕ}
  {H : ℕ → Ω → I → FDisk} {S : Word → ℕ → I → FDisk} {R : Word × (ℕ → FDisk) → I → FDisk} {k : ℕ} {x : State × (Seeds Ω × I)}

/-- The exploration of the filled disk. -/
lemma fits_fill (h : Fits k x.1.1 (pieces H S s x.1 x.2.1) (R (x.1.1, pieces H S s x.1 x.2.1) x.2.2) ∧
      ∀ i₀ C, i₀ < x.1.1.2.length → C.1.1 = childAt x.1.1 i₀ →
        Fits k x.1.1 (Function.update (pieces H S s x.1 x.2.1) i₀ C) (R (x.1.1, Function.update (pieces H S s x.1 x.2.1) i₀ C) x.2.2))
    {C : FDisk} (hC : C.1.1 = perim s pick x.1) :
    Fits k x.1.1 (put (hole s pick x.1) (pieces H S s x.1 x.2.1) C) (fillAt s pick H S R x C) := by
  simp only [fillAt, perim] at hC ⊢
  cases hh : hole s pick x.1 with
  | none => exact h.1
  | some i =>
    obtain ⟨m, -, -, hi⟩ := hole_spec hh
    rw [hh] at hC
    exact h.2 i C hi hC

/-- The volume of the outside. -/
theorem outside_vol (h : ∀ C : FDisk, C.1.1 = perim s pick x.1 →
      Fits k x.1.1 (put (hole s pick x.1) (pieces H S s x.1 x.2.1) C) (fillAt s pick H S R x C)) :
    ∃ K, ∀ C : FDisk, C.1.1 = perim s pick x.1 → vol (fillAt s pick H S R x C).1 = K + vol C.1 := by
  cases hh : hole s pick x.1 with
  | none =>
    refine ⟨∑ i ∈ Finset.range (x.1.1.2.length + 1), vol (pieces H S s x.1 x.2.1 i).1 + (x.1.1.2.map stepVol).sum, fun C hC => ?_⟩
    have h1 := fits_vol (h C hC)
    have h2 : vol C.1 = 0 := vol_zero (by rw [hC, perim, hh]; rfl)
    rw [hh] at h1
    rw [h1, h2]; rfl
  | some i =>
    obtain ⟨m, -, -, hi⟩ := hole_spec hh
    refine ⟨∑ j ∈ (Finset.range (x.1.1.2.length + 1)).erase i, vol (pieces H S s x.1 x.2.1 j).1 + (x.1.1.2.map stepVol).sum,
      fun C hC => ?_⟩
    have h1 := fits_vol (h C hC)
    rw [hh] at h1
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_lt hi))]
    have h2 : ∑ j ∈ (Finset.range (x.1.1.2.length + 1)).erase i, vol (put (some i) (pieces H S s x.1 x.2.1) C j).1 =
        ∑ j ∈ (Finset.range (x.1.1.2.length + 1)).erase i, vol (pieces H S s x.1 x.2.1 j).1 :=
      Finset.sum_congr rfl fun j hj => by
        simp only [put, Option.elim, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3 : put (some i) (pieces H S s x.1 x.2.1) C i = C := by simp only [put, Option.elim, Function.update_self]
    rw [h2, h3]; omega

/-- The clause of `OpenStep.Exterior` at one level; the number is read from one reference filling `C₀`. -/
theorem exterior_level (h : Fits k x.1.1 (pieces H S s x.1 x.2.1) (R (x.1.1, pieces H S s x.1 x.2.1) x.2.2) ∧
      ∀ i₀ C, i₀ < x.1.1.2.length → C.1.1 = childAt x.1.1 i₀ →
        Fits k x.1.1 (Function.update (pieces H S s x.1 x.2.1) i₀ C) (R (x.1.1, Function.update (pieces H S s x.1 x.2.1) i₀ C) x.2.2))
    {C₀ : FDisk} (hC₀ : C₀.1.1 = perim s pick x.1) :
    (vol (fillAt s pick H S R x C₀).1 - vol C₀.1 + perim s pick x.1) % 2 = k % 2 ∧
      ∀ C : FDisk, C.1.1 = perim s pick x.1 → (fillAt s pick H S R x C).1.1 = k ∧
        S03.diskVolume (fillAt s pick H S R x C).1.2 = vol (fillAt s pick H S R x C₀).1 - vol C₀.1 + S03.diskVolume C.1.2 := by
  obtain ⟨K, hK⟩ := outside_vol (k := k) (R := R) (pick := pick) fun C hC => fits_fill h hC
  have h0 := hK C₀ hC₀
  have p1 := vol_parity (fillAt s pick H S R x C₀).1
  have p2 := vol_parity C₀.1
  rw [(fits_fill h hC₀).1] at p1
  rw [hC₀] at p2
  refine ⟨by omega, fun C hC => ⟨(fits_fill h hC).1, ?_⟩⟩
  have h1 := hK C hC
  change vol _ = _ + vol _
  omega

end CriticalFK.P488
#print axioms CriticalFK.P488.exterior_level
