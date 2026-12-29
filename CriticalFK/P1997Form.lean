import CriticalFK.P1697Typical
import CriticalFK.P1694Typical
import CriticalFK.P1997Defs

/-! P1997: at a typical sample the coordinates of the labels of a node are given by their positions (`P1697.labels_form` without a run). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1697 P560

theorem form_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) (hL : LabelFine (p.limit ω).tree) {a : S12.Address} {v : S12.PrimaryNode}
    (hv : (p.limit ω).tree a = .inr v) : v.2.2.2.2.2.2.2 = ordered (labelAt (p.limit ω).tree a) := by
  have hn : Tendsto (fun n => Sum.elim (fun _ => v) id (tr p ω n a)) atTop (𝓝 v) := by
    have h1 := T.conv.node a
    rw [hv] at h1
    exact ((continuous_const.sumElim continuous_id : Continuous (Sum.elim (fun _ : Unit => v) id)).tendsto _).comp h1
  unfold ordered
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · have h1 := (keyed_label T a j).1
    have e : P964.limT (p.limit ω) a = P964.tl ((p.limit ω).sources (Encodable.encode a)) v := by unfold P964.limT; rw [hv]; rfl
    rw [e] at h1
    exact h1
  · set i₁ := i.unpair.1
    set i₂ := i.unpair.2
    have h1 : Tendsto (fun n => (Sum.elim (fun _ => v) id (tr p ω n a)).2.2.2.2.2.2.2.2 i) atTop (𝓝 (v.2.2.2.2.2.2.2.2 i)) :=
      ((show Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.2.2 i by fun_prop).tendsto _).comp hn
    have form : ∀ᶠ n in atTop, ∃ k₁ k₂ : ℕ, ∃ l : ℝ, 0 < l ∧ labelAt (tr p ω n) a i₁ = k₁ / l ∧ labelAt (tr p ω n) a i₂ = k₂ / l ∧ (i₁ = i₂ → k₁ = k₂) ∧
        (Sum.elim (fun _ => v) id (tr p ω n a)).2.2.2.2.2.2.2.2 i = .inr (if k₁ ≤ k₂ then 0 else 1) := by
      filter_upwards [data_ev T a] with n ⟨d, q1, q2, _, q3, _⟩
      obtain ⟨u, hu, -⟩ := all_targets (x := p.finite n ω) q3 i₁
      obtain ⟨w, hw, -⟩ := all_targets (x := p.finite n ω) q3 i₂
      refine ⟨_, _, d.disk.filling.1, by exact_mod_cast q2, label_fin q1 hu, label_fin q1 hw, fun h => ?_, ?_⟩
      · rw [h] at hu; cases hu.symm.trans hw; rfl
      · simp only [tr, finitePrimary, q1, Sum.elim_inr, id, callerNode]
        rw [show d.targetAt (p.finite n ω).2.1 i.unpair.1 = some u from hu, show d.targetAt (p.finite n ω).2.1 i.unpair.2 = some w from hw]
    have h2 : v.2.2.2.2.2.2.2.2 i ∈ range (Sum.inr : ℕ → Unit ⊕ ℕ) := by
      refine isClosed_range_inr.mem_of_tendsto h1 ?_
      filter_upwards [form] with n ⟨_, _, _, _, _, _, _, q⟩
      exact ⟨_, q.symm⟩
    obtain ⟨r, hr⟩ := h2
    rw [← hr] at h1
    have h3 := P964.eq_inr h1
    dsimp only
    rw [← hr]
    congr 1
    rcases lt_trichotomy (labelAt (p.limit ω).tree a i₁) (labelAt (p.limit ω).tree a i₂) with hl | hl | hl
    · rw [ite_eq_left hl.le]
      obtain ⟨n, ⟨k₁, k₂, l, hl0, q1, q2, -, q3⟩, q4, q5⟩ := (form.and (h3.and ((label_lim' T a i₁).eventually_lt (label_lim' T a i₂) hl))).exists
      rw [q1, q2, div_lt_div_iff_of_pos_right hl0] at q5
      rw [q3, ite_eq_left (by exact_mod_cast q5.le)] at q4
      exact (Sum.inr.inj q4).symm
    · rw [ite_eq_left hl.le]
      by_cases hp : Present (p.limit ω).tree a i₁
      · have hij := hL.inj a i₁ i₂ hp hl
        obtain ⟨n, ⟨k₁, k₂, l, hl0, -, -, q2, q3⟩, q4⟩ := (form.and h3).exists
        rw [q3, ite_eq_left (q2 hij).le] at q4
        exact (Sum.inr.inj q4).symm
      · have h4 := hL.outside a i₁ i₂ hp (by unfold Present at hp ⊢; rwa [← hl])
        simp only [P560.orderAt, hv, Sum.elim_inr, i₁, i₂, Nat.pair_unpair, ← hr, id] at h4
        exact h4
    · rw [ite_eq_right (not_le.2 hl)]
      obtain ⟨n, ⟨k₁, k₂, l, hl0, q1, q2, -, q3⟩, q4, q5⟩ := (form.and (h3.and ((label_lim' T a i₂).eventually_lt (label_lim' T a i₁) hl))).exists
      rw [q1, q2, div_lt_div_iff_of_pos_right hl0] at q5
      rw [q3, ite_eq_right (not_le.2 (by exact_mod_cast q5))] at q4
      exact (Sum.inr.inj q4).symm

theorem label_le {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) (a : S12.Address) (j : ℕ) : labelAt (p.limit ω).tree a j ≤ 1 := by
  by_cases h : Present (p.limit ω).tree a j
  · exact le_of_lt h
  · exact (P1694.label_one T h).le

end CriticalFK.P1997
