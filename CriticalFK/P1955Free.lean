import CriticalFK.P1955Sums

/-! P1955: the free mass of all nuisance stages whose first integers lie in a thin slab. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1955
open I01 P1431 P1406 P1298

/-- A slab in a product sum in which disjoint pairs of coordinates carry one more weight. One thin direction is enough. -/
theorem paired_slab {D : ℕ} {N : Type} [Fintype N] (φ : N ⊕ N → Fin D) (hφ : Function.Injective φ)
    (w : Fin D → ℝ) (X : ℝ) (b : ℤ → ℝ≥0∞) (g : ℤ × ℤ → ℝ≥0∞) (A G ε : ℝ≥0∞)
    (hA : ∑' y, b y ≤ A) (hG : ∑' z : ℤ × ℤ, b z.1 * b z.2 * g z ≤ G)
    (h : (∃ k, k ∉ range φ ∧ ∀ x : ℝ, ∑' y : ℤ, (if |w k * y + x| ≤ X then b y else 0) ≤ ε * A) ∨
      ∃ i, ∀ x : ℝ, ∑' z : ℤ × ℤ, (if |w (φ (.inl i)) * z.1 + w (φ (.inr i)) * z.2 + x| ≤ X then
        b z.1 * b z.2 * g z else 0) ≤ ε * G) :
    ∑' Y : Fin D → ℤ, (if |∑ k, w k * (Y k : ℝ)| ≤ X then
      (∏ k, b (Y k)) * ∏ i, g (Y (φ (.inl i)), Y (φ (.inr i))) else 0) ≤
      ε * (A ^ Fintype.card {k : Fin D // k ∉ range φ} * G ^ Fintype.card N) := by
  let R := {k : Fin D // k ∉ range φ}
  let q : (Fin D → ℤ) → (R → ℤ) × (N → ℤ × ℤ) :=
    fun Y => (fun k => Y k.1, fun i => (Y (φ (.inl i)), Y (φ (.inr i))))
  have hq : Function.Injective q := by
    intro Y Y' h
    funext k
    by_cases hk : k ∈ range φ
    · obtain ⟨i | i, rfl⟩ := hk
      · exact congrArg Prod.fst (congrFun (congrArg Prod.snd h) i)
      · exact congrArg Prod.snd (congrFun (congrArg Prod.snd h) i)
    · exact congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  let u (r : R → ℤ) : ℝ := ∑ k, w k.1 * (r k : ℝ)
  let v (z : N → ℤ × ℤ) : ℝ := ∑ i, (w (φ (.inl i)) * ((z i).1 : ℝ) + w (φ (.inr i)) * ((z i).2 : ℝ))
  let F : (R → ℤ) × (N → ℤ × ℤ) → ℝ≥0∞ := fun p => if |u p.1 + v p.2| ≤ X then
    (∏ k, b (p.1 k)) * ∏ i, (b (p.2 i).1 * b (p.2 i).2 * g (p.2 i)) else 0
  have hmem : ∀ k, k ∈ (Finset.univ.image φ)ᶜ ↔ k ∉ range φ := by simp
  have h1 : ∀ Y : Fin D → ℤ, (if |∑ k, w k * (Y k : ℝ)| ≤ X then
      (∏ k, b (Y k)) * ∏ i, g (Y (φ (.inl i)), Y (φ (.inr i))) else 0) = F (q Y) := by
    intro Y
    have e1 : ∑ k, w k * (Y k : ℝ) = u (q Y).1 + v (q Y).2 := by
      rw [← Finset.sum_add_sum_compl (Finset.univ.image φ), Finset.sum_image fun _ _ _ _ h => hφ h,
        Fintype.sum_sum_type, ← Finset.sum_add_distrib,
        Finset.sum_subtype _ hmem fun k => w k * (Y k : ℝ), add_comm]
    have e2 : ∏ k, b (Y k) = (∏ k : R, b (Y k.1)) *
        ∏ i, (b (Y (φ (.inl i))) * b (Y (φ (.inr i)))) := by
      rw [← Finset.prod_mul_prod_compl (Finset.univ.image φ), Finset.prod_image fun _ _ _ _ h => hφ h,
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib,
        Finset.prod_subtype _ hmem fun k => b (Y k), mul_comm]
    simp only [F, e1]
    split_ifs
    · rw [e2, mul_assoc, ← Finset.prod_mul_distrib]
    · rfl
  rw [tsum_congr h1]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hq F).trans ?_
  have hA' : ∑' r : R → ℤ, ∏ k, b (r k) ≤ A ^ Fintype.card R := by
    rw [tsum_pi fun (_ : R) y => b y, Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left' hA _
  have hG' : ∑' z : N → ℤ × ℤ, ∏ i, (b (z i).1 * b (z i).2 * g (z i)) ≤ G ^ Fintype.card N := by
    rw [tsum_pi fun (_ : N) (z : ℤ × ℤ) => b z.1 * b z.2 * g z, Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left' hG _
  have hcut : ∀ {ι : Type} [Fintype ι] (a : ι → ℝ) (i : ι) (y : ℝ), a i = y →
      ∑ j, a j = y + ∑ j : {j // j ≠ i}, a j.1 := fun a i y h => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, h]
  rcases h with ⟨k₀, hk₀, h⟩ | ⟨i₀, h⟩
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have h2 : ∀ z : N → ℤ × ℤ, ∑' r, F (r, z) ≤
        (∏ i, (b (z i).1 * b (z i).2 * g (z i))) * (ε * A ^ Fintype.card R) := by
      intro z
      have e : ∀ r, F (r, z) = (∏ i, (b (z i).1 * b (z i).2 * g (z i))) *
          (if |u r + v z| ≤ X then ∏ k, b (r k) else 0) := fun r => by
        simp only [F]; split_ifs
        · rw [mul_comm]
        · rw [mul_zero]
      simp only [e, ENNReal.tsum_mul_left]
      refine mul_le_mul_right (prod_slab (fun _ => b) (fun r => |u r + v z| ≤ X) ⟨k₀, hk₀⟩ A ε
        (fun _ => hA) fun r => ?_) _
      refine le_trans (le_of_eq (tsum_congr fun y => ?_))
        (h (∑ j : {j : R // j ≠ ⟨k₀, hk₀⟩}, w j.1.1 * (r j.1 : ℝ) + v z))
      have e3 : ∀ r' : R → ℤ, r' ⟨k₀, hk₀⟩ = y → (∀ j ≠ ⟨k₀, hk₀⟩, r' j = r j) → u r' =
          w k₀ * y + ∑ j : {j : R // j ≠ ⟨k₀, hk₀⟩}, w j.1.1 * (r j.1 : ℝ) := by
        intro r' q1 q2
        simp only [u]
        rw [hcut _ (⟨k₀, hk₀⟩ : R) (w k₀ * y) (by rw [q1])]
        congr 1
        exact Finset.sum_congr (by ext; simp) fun j _ => by rw [q2 _ j.2]
      refine congrArg (fun t : ℝ => if |t| ≤ X then b y else 0) ?_
      rw [← add_assoc]
      refine congrArg (· + v z) (e3 _ ?_ fun j hj => ?_)
      · exact dite_eq_left rfl
      · exact dite_eq_right hj
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left hG' _).trans (le_of_eq (by ring))
  · rw [ENNReal.tsum_prod']
    have h2 : ∀ r : R → ℤ, ∑' z, F (r, z) ≤ (∏ k, b (r k)) * (ε * G ^ Fintype.card N) := by
      intro r
      have e : ∀ z, F (r, z) = (∏ k, b (r k)) *
          (if |u r + v z| ≤ X then ∏ i, (b (z i).1 * b (z i).2 * g (z i)) else 0) := fun z => by
        simp only [F]; split_ifs
        · rfl
        · rw [mul_zero]
      simp only [e, ENNReal.tsum_mul_left]
      refine mul_le_mul_right (prod_slab (fun _ (z : ℤ × ℤ) => b z.1 * b z.2 * g z)
        (fun z => |u r + v z| ≤ X) i₀ G ε (fun _ => hG) fun z => ?_) _
      refine le_trans (le_of_eq (tsum_congr fun y => ?_))
        (h (∑ j : {j // j ≠ i₀}, (w (φ (.inl j.1)) * ((z j.1).1 : ℝ) +
          w (φ (.inr j.1)) * ((z j.1).2 : ℝ)) + u r))
      have e3 : v (Function.update z i₀ y) = (w (φ (.inl i₀)) * y.1 + w (φ (.inr i₀)) * y.2) +
          ∑ j : {j // j ≠ i₀}, (w (φ (.inl j.1)) * ((z j.1).1 : ℝ) +
            w (φ (.inr j.1)) * ((z j.1).2 : ℝ)) := by
        simp only [v]
        rw [hcut _ i₀ (w (φ (.inl i₀)) * y.1 + w (φ (.inr i₀)) * y.2) (by rw [Function.update_self])]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Function.update_of_ne j.2]
      rw [e3, add_comm (u r), add_assoc]
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left hA' _).trans (le_of_eq (by ring))

/-- Stages whose first integers lie in the slab |w·Y| ≤ ηP. -/
def slab (c : FiniteChartCode) (w : Fin c.firsts → ℝ) (η P : ℝ) : Set (NuisanceStage c) :=
  {n | |∑ k, w k * (n.2.1 k : ℝ)| ≤ η * P}

/-- **The free mass of a thin slab is a small part of the free mass.** -/
theorem slab_free (c : FiniteChartCode) {w : Fin c.firsts → ℝ} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
      ∑' n : NuisanceStage c, (if n ∈ slab c w η P then freeMass c P n else 0) ≤
        ENNReal.ofReal ε * freeSize c P := by
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hw
  have hcard : Fintype.card {k : Fin c.firsts // k ∉ range φ} =
      c.firsts - 2 * Fintype.card (FreeSweep c) := by
    have h2 : Fintype.card {k : Fin c.firsts // k ∈ range φ} =
        2 * Fintype.card (FreeSweep c) := by
      rw [← Fintype.card_congr (Equiv.ofInjective φ hφ), Fintype.card_sum]; ring
    have h3 := Fintype.card_subtype_compl fun k => k ∈ range φ
    rw [Fintype.card_fin, h2] at h3
    exact h3
  -- the thin direction
  have hthin : ∃ η > 0, ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
      (∃ k, k ∉ range φ ∧ ∀ x : ℝ, ∑' y : ℤ, (if |w k * y + x| ≤ η * P then gw P y else 0) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.exp 1 * P)) ∨
      ∃ i, ∀ x : ℝ, ∑' z : ℤ × ℤ, (if |w (φ (.inl i)) * z.1 + w (φ (.inr i)) * z.2 + x| ≤ η * P then
        gw P z.1 * gw P z.2 * ending (F05.peelingTime P) z else 0) ≤
          ENNReal.ofReal ε * ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) := by
    by_cases hk : k₀ ∈ range φ
    · have h1 : ∃ i, w (φ (.inl i)) ≠ 0 ∨ w (φ (.inr i)) ≠ 0 := by
        obtain ⟨i | i, rfl⟩ := hk
        · exact ⟨i, .inl hk₀⟩
        · exact ⟨i, .inr hk₀⟩
      obtain ⟨i, hi⟩ := h1
      obtain ⟨η, hη, P₀, h⟩ := sweep_sum hi hε
      exact ⟨η, hη, P₀, fun P hP hP1 => .inr ⟨i, h P hP hP1⟩⟩
    · obtain ⟨η, hη, P₀, h⟩ := line_sum hk₀ hε
      exact ⟨η, hη, P₀, fun P hP hP1 => .inl ⟨k₀, hk, h P hP hP1⟩⟩
  obtain ⟨η, hη, P₀, hthin⟩ := hthin
  refine ⟨η, hη, P₀, fun P hP hP1 => ?_⟩
  have hP0 : 0 < P := by linarith
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP1
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, ending T (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [P1297.sweepWordMass, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have hG : ∑' z : ℤ × ℤ, gw P z.1 * gw P z.2 * ending T z ≤ ENNReal.ofReal (2 * Real.exp 2 * T) :=
    (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_left zero_le
      (mul_le_one' (gw_le_one _ _) (gw_le_one _ _))).trans (ending_sum hT.le)
  have hmain := paired_slab φ hφ w (η * P) (gw P) (ending T) _ _ (ENNReal.ofReal ε)
    (gw_sum hP1.le) hG (hthin P hP hP1)
  rw [hcard] at hmain
  let D (Y : Fin c.firsts → ℤ) : ℝ≥0∞ := if |∑ k, w k * (Y k : ℝ)| ≤ η * P then ∏ k, gw P (Y k) else 0
  have e1 : ∀ n : NuisanceStage c, (if n ∈ slab c w η P then freeMass c P n else 0) =
      (∏ j, chunkWeight c P j (n.1 j)) * (D n.2.1 *
        ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := by
    intro n
    rw [freeMass_eq c hP0]
    by_cases h : |∑ k, w k * (n.2.1 k : ℝ)| ≤ η * P
    · simp only [D]
      rw [ite_eq_left (show n ∈ slab c w η P from h), ite_eq_left h]
    · simp only [D]
      rw [ite_eq_right (show n ∉ slab c w η P from h), ite_eq_right h, zero_mul, mul_zero]
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have h1 : ∑' e : F07.IntVec c.key.schema.chunks, ∏ j, chunkWeight c P j (e j) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) := by
    refine le_trans (le_of_eq (tsum_congr fun e => Finset.prod_congr rfl fun j _ => ?_))
      (chunk_free_sum c P hP1)
    unfold chunkWeight gw
    split_ifs <;> try rfl
    rw [div_pow, Real.sq_sqrt hP0.le]
    congr 2; field_simp
  have h2 : ∑' p : F07.IntVec c.firsts × (Fin c.key.schema.sweeps → List S08.RawMove),
      D p.1 * ∏ i, P1297.sweepWordMass c P p.1 i (p.2 i) ≤
      ENNReal.ofReal ε * (ENNReal.ofReal (4 * Real.exp 1 * P) ^
        (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          ENNReal.ofReal (2 * Real.exp 2 * T) ^ Fintype.card (FreeSweep c)) := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans
      (le_trans (le_of_eq (tsum_congr fun Y => ?_)) hmain)
    simp only [D]
    split_ifs
    · rfl
    · rw [zero_mul]
  refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
  simp only [freeSize]; ring

end CriticalFK.P1955
