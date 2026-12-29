import CriticalFK.P2141

/-! P2140: a table which is shown in the limit finds the births of the listed children for large sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2140
open I01 P1856 P2046 P2141
open P1295 (nodePerim)

/-- **For large sizes the table finds the births of the listed children** (the proof is a part of the proof of `P2141.Gap4_of`). -/
theorem ready_ae (hB : Base) (C : Case) (e : ℕ) (h : Table) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) →
    ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → Ready (C.scene j s).real.sample.2.1 h d ∧ 0 < d.disk.filling.1 := by
  filter_upwards [born_ae hB C e, size_ae hB C e, fit_ae C, bit_ae hB C] with s hborn hsize hfit hbit hS
  have hP := scale_atTop C
  -- sizes of the listed callers
  have hpos : ∀ᶠ j in atTop, ∀ r ∈ h, 0 < size C e s j r.1 := by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    filter_upwards [(hsize r.1).eventually_const_lt (hS.nodes r hr), hP.eventually_gt_atTop 0] with j h1 h2
    simpa using (lt_div_iff₀ h2).1 h1
  have split : ∀ {Q : ℕ → Row → S12.Address → ℕ → Prop}, (∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → ∀ᶠ j in atTop, Q j r a i) →
      ∀ᶠ j in atTop, ∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → Q j r a i := fun {Q} hQ => by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    rcases List.eq_nil_or_concat r.1 with h0 | ⟨a, i, h0⟩
    · exact .of_forall fun j a i h1 => by rw [h0] at h1; simp at h1
    · rw [List.concat_eq_append] at h0
      filter_upwards [hQ r hr a i h0] with j hj a' i' h1
      obtain ⟨rfl, h2⟩ := List.append_inj' (h0.symm.trans h1) rfl
      cases h2
      exact hj
  have hb := split (Q := fun j _ a i => ∀ d ca, entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some ca →
    Born (C.scene j s).real.sample.2.1 ca i) fun r _ a i _ => hborn a i
  have hw := split (Q := fun j r a i => (r.2.1.1 : ℝ) * size C e s j a < size C e s j (a ++ [i]) ∧ size C e s j (a ++ [i]) < r.2.1.2 * size C e s j a ∧
      ∀ k ≤ i + 1, k ≠ i → size C e s j (a ++ [k]) < r.2.1.1 * size C e s j a ∨ (r.2.1.2 : ℝ) * size C e s j a < size C e s j (a ++ [k])) fun r hr a i h0 => by
    obtain ⟨a', ⟨p, q⟩, Bs⟩ := r
    dsimp only at h0
    subst h0
    obtain ⟨-, hwin⟩ := hS.window a i p q Bs hr
    have low : ∀ {u : ℚ} {A A' : S12.Address}, (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) < nodePerim ((Case.look C e s).2.1 A') →
        ∀ᶠ j in atTop, (u : ℝ) * size C e s j A < size C e s j A' := fun {u A A'} h1 => by
      filter_upwards [((hsize A).const_mul (u : ℝ)).eventually_lt (hsize A') h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have high : ∀ {u : ℚ} {A A' : S12.Address}, nodePerim ((Case.look C e s).2.1 A') < (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) →
        ∀ᶠ j in atTop, size C e s j A' < (u : ℝ) * size C e s j A := fun {u A A'} h1 => by
      filter_upwards [(hsize A').eventually_lt ((hsize A).const_mul (u : ℝ)) h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have hi := hwin i
    rw [ite_eq_left rfl] at hi
    refine (low hi.1).and ((high hi.2).and ((Filter.eventually_all_finite (finite_Iic (i + 1))).2 fun k _ => ?_))
    by_cases hk : k = i
    · exact .of_forall fun j h1 => absurd hk h1
    have h1 := hwin k
    rw [ite_eq_right hk] at h1
    rcases h1 with h1 | h1
    · exact (high h1).mono fun j hj _ => .inl hj
    · exact (low h1).mono fun j hj _ => .inr hj
  filter_upwards [hpos, hb, hw, hfit] with j j1 j2 j3 j4 d hd
  have hg := (disk_of_entry (hbit j) j4.2 hd).1
  simp only [size_entry hd] at j1 j3
  have H : Sized (C.scene j s).real.sample.2.1 h d := by
    refine ⟨exact_of_good hg.2, j1, fun a i hi c hc => ?_, fun a i p q Bs hr => ?_⟩
    · obtain ⟨w, Bs, hr⟩ := hi
      exact j2 _ hr a i rfl d c hd hc
    · exact ⟨(hS.window a i p q Bs hr).1, j3 _ hr a i rfl⟩
  have R := ready_of hS.once (fun r hr => (hS.balls r hr).1) H
  refine ⟨R, ?_⟩
  obtain ⟨w, Bs, hr⟩ := hS.root
  have h0 := j1 _ hr
  rw [sz_some (a := []) (c := d) rfl] at h0
  exact_mod_cast h0

end CriticalFK.P2140
