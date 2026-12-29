import CriticalFK.I01StatementsProjections

/-! Proved lattice glue of Lemmas 7.11 and 7.12 on the actual chart library. -/
noncomputable section
open Set MeasureTheory CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.I01

theorem fibers_general {Ω : Type*} [MeasurableSpace Ω] (e : S12.ProjectionExperiment Ω)
    (hs : S12.L7_11_split e) (hf : S12.U7_11a_first e) : S12.L7_11_fibers e := by
  intro h
  filter_upwards [hs h, hf h] with ω h₁ h₂
  intro δ
  exact ⟨fun z => free_retained_coordinates _ h₁ _ h₂ _ z,
    fun x₀ hx₀ => fixed_coordinate_fibers _ h₁ _ _ _ hx₀⟩

theorem columns_general {Ω : Type*} [MeasurableSpace Ω] (e : S12.ProjectionExperiment Ω)
    (hs : S12.L7_11_split e) (hb : S12.U7_11b e) : S12.L7_11_columns e := by
  obtain ⟨bound, hb⟩ := hb
  refine ⟨bound, fun h => ?_⟩
  filter_upwards [hs h, hb h] with ω h₁ h₂
  have hR : ∀ (a : Fin (e.r h)) (b : Fin (e.patches h)), ∃ v : IntVec (e.dim h b),
      (a ∉ (e.projection h ω).localColumns b → v = 0) ∧
      v ∈ intBox (e.dim h b) (bound ((e.projection h ω).complexity b)) ∧
      (e.projection h ω).column a b - v ∈ (e.projection h ω).lattice b := by
    intro a b
    by_cases ha : a ∈ (e.projection h ω).localColumns b
    · obtain ⟨v, hv, hv'⟩ := (h₂ b a).2 ha
      exact ⟨v, fun hn => (hn ha).elim, hv, hv'⟩
    · refine ⟨0, fun _ => rfl, ?_, by simpa using (h₂ b a).1 ha⟩
      simp [intBox]
  choose R hR₀ hR₁ hR₂ using hR
  obtain ⟨t, ht⟩ := simultaneous_column_reduction (e.projection h ω).M h₁
    (fun a => (e.projection h ω).column a) R hR₂
  refine ⟨t, R, fun a b => ⟨hR₀ a b, hR₁ a b⟩, fun δ Y => ?_⟩
  rw [ht δ Y]
  congr 1
  conv_rhs => rw [← Finset.univ_sum_single δ, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [S12.LocalProjection.column, ← map_smul]
  congr 1
  funext i
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

theorem intBox_mono {n R R' : ℕ} (h : R ≤ R') : intBox n R ⊆ intBox n R' := by
  intro x hx i
  have := hx i
  constructor <;> omega

theorem bounded_general {Ω : Type*} [MeasurableSpace Ω] (e : S12.ProjectionExperiment Ω)
    (h₁ : S12.U7_11a e) (h₂ : S12.U7_11b e)
    (h₃ : ∃ bound : ℕ → ℕ, ∀ h, ∀ᵐ ω ∂e.law h, ∀ b, ∃ y : IntVec (e.d h),
      (e.projection h ω).M y b + (e.projection h ω).c b ∈
        intBox (e.dim h b) (bound ((e.projection h ω).complexity b))) :
    S12.L7_12_bounded e := by
  obtain ⟨β₁, h₁⟩ := h₁
  obtain ⟨β₂, h₂⟩ := h₂
  obtain ⟨β₃, h₃⟩ := h₃
  intro N
  refine ⟨∑ n ∈ Finset.range (N+1), (β₁ n + β₂ n + β₃ n), fun h => ?_⟩
  filter_upwards [h₁ h, h₂ h, h₃ h] with ω H₁ H₂ H₃
  intro b hb
  have hle : β₁ ((e.projection h ω).complexity b) + β₂ ((e.projection h ω).complexity b) +
      β₃ ((e.projection h ω).complexity b) ≤
      ∑ n ∈ Finset.range (N+1), (β₁ n + β₂ n + β₃ n) :=
    Finset.single_le_sum (f := fun n => β₁ n + β₂ n + β₃ n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hb))
  obtain ⟨hspan, -, hbd⟩ := H₁
  refine ⟨(hbd b).1.trans hb, fun k columns hinj hrange => ⟨?_, ?_⟩⟩
  · have : k = ((e.projection h ω).localColumns b).card := by
      rw [← Set.ncard_coe_finset, ← hrange, ← Set.image_univ,
        Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    rw [this]
    exact (hbd b).2.1.trans hb
  · refine local_type_of_counting (patchMap (e.projection h ω).M b) _ hspan ?_ _ _ ?_ ?_
    · exact fun g hg => intBox_mono (by omega) ((hbd b).2.2 g hg)
    · intro a
      have ha : columns a ∈ (e.projection h ω).localColumns b := by
        have : columns a ∈ (↑((e.projection h ω).localColumns b) : Set _) :=
          hrange ▸ Set.mem_range_self a
        exact this
      obtain ⟨v, hv, y, hy⟩ := (H₂ b (columns a)).2 ha
      refine ⟨-y, ?_⟩
      have he : patchMap (e.projection h ω).M b (-y) + (e.projection h ω).column (columns a) b =
          v := by rw [map_neg, hy]; abel
      exact he.symm ▸ intBox_mono (by omega) hv
    · obtain ⟨y, hy⟩ := H₃ b
      exact ⟨y, intBox_mono (by omega) hy⟩

theorem L7_11_fibers_of (h : L7_11_split) (h' : U7_11a_first) : L7_11_fibers :=
  fun Ω _ p B b A hb hp => fibers_general _ (h Ω p B b A hb hp) (h' Ω p B b A hb hp)

theorem L7_11_columns_of (h : L7_11_split) (h' : U7_11b) : L7_11_columns :=
  fun Ω _ p B b A hb hp => columns_general _ (h Ω p B b A hb hp) (h' Ω p B b A hb hp)

/-- The atoms and the slots may come from two different records. -/
theorem L7_12_bounded_of (h₁ : U7_11a) (h₂ : U7_11b) (h₃ : U7_12a) : L7_12_bounded := by
  intro Ω _ p B b A hb hp
  obtain ⟨A₁, H₁⟩ := h₁ Ω p B b hb hp
  obtain ⟨A₃, β, H₃⟩ := h₃ Ω p B b hb hp
  have := bounded_general (chartProjections p b A₁) H₁ (h₂ Ω p B b A₁ hb hp)
    ⟨β, fun h => (H₃ h).mono fun z hz a => by
      obtain ⟨n, w, -, -, -, hw⟩ := (hz a).exists
      exact ⟨_, hw⟩⟩
  exact fun N => this N

/-- Lemma 7.11 and Lemma 7.12 need only the four geometric statements. -/
theorem L7_11_L7_12_of (h₁ : U7_11a) (h₂ : U7_11a_first) (h₃ : U7_11b) (h₄ : U7_12a) :
    L7_11 ∧ L7_12 :=
  have hs := L7_11_split_of h₁
  ⟨L7_11_of hs (L7_11_columns_of hs h₃) (L7_11_fibers_of hs h₂),
    L7_12_of (L7_12_bounded_of h₁ h₃ h₄)⟩

#print axioms L7_11_L7_12_of

end CriticalFK.I01
