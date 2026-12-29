import CriticalFK.P1726Core
import CriticalFK.P1663Lists
import CriticalFK.P841

/-! P1726: the eligible slots of a list of independent uniform numbers, counted from the source, are independent and uniform. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1726
open I01 P842 P957 P1662

/-- Thinning of an independent list on a finite alphabet. -/
theorem thin_law {n : ℕ} (μ : Measure (Fin (n+1))) [IsProbabilityMeasure μ] (hμ : ∀ a, μ {a} ≠ 0) {T : Set (Fin (n+1))}
    (hT : T.Nonempty) : Measurable (fun u : ℕ → Fin (n+1) => fun m => u (Nat.nth (fun j => u j ∈ T) m)) ∧
    (Measure.infinitePi fun _ : ℕ => μ).map (fun u m => u (Nat.nth (fun j => u j ∈ T) m)) =
      Measure.infinitePi fun _ : ℕ => cond μ T := by
  obtain ⟨r, tag, b, hb, hp⟩ : ∃ (r : ℕ) (tag : Fin (n+1) → Fin (r+1)) (b : Fin (r+1)), {a | tag a = b} = T ∧
      ∀ b, μ {a | tag a = b} ≠ 0 := by
    have pos : ∀ {A : Set (Fin (n+1))}, A.Nonempty → μ A ≠ 0 := fun ⟨a, ha⟩ h =>
      hμ a (measure_mono_null (singleton_subset_iff.2 ha) h)
    by_cases hc : Tᶜ.Nonempty
    · have h0 : {a : Fin (n+1) | (if a ∈ T then (0 : Fin 2) else 1) = 0} = T := by
        ext a; by_cases ha : a ∈ T <;> simp [ha]
      have h1 : {a : Fin (n+1) | (if a ∈ T then (0 : Fin 2) else 1) = 1} = Tᶜ := by
        ext a; by_cases ha : a ∈ T <;> simp [ha]
      refine ⟨1, fun a => if a ∈ T then 0 else 1, 0, h0, fun b => ?_⟩
      obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
      · rw [h0]; exact pos hT
      · rw [h1]; exact pos hc
    · have hu : T = univ := by rwa [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
      refine ⟨0, fun _ => 0, 0, by rw [hu]; simp, fun b => ?_⟩
      have : {a : Fin (n+1) | (0 : Fin 1) = b} = univ := by ext a; simp [Subsingleton.elim (0 : Fin 1) b]
      rw [this]; exact pos ⟨0, trivial⟩
  subst hb
  obtain ⟨h1, h2⟩ := P841.Gap4_of n r μ tag inferInstance hp
  have h3 : Measurable fun u : ℕ → Fin (n+1) => P657.thin tag u b := (measurable_pi_apply b).comp h1
  have hcl : ∀ b, IsProbabilityMeasure (cond μ {a | tag a = b}) := fun b => cond_isProbabilityMeasure (hp b)
  have ht : Measurable fun (u : ℕ → Fin (n+1)) j => tag (u j) :=
    measurable_pi_iff.2 fun j => (measurable_of_finite tag).comp (measurable_pi_apply j)
  refine ⟨h3, ?_⟩
  have h4 := congrArg (fun M : Measure ((ℕ → Fin (r+1)) × (Fin (r+1) → ℕ → Fin (n+1))) => M.map fun p => p.2 b) h2

  have h5 : Measurable fun p : (ℕ → Fin (r+1)) × (Fin (r+1) → ℕ → Fin (n+1)) => p.2 b := (measurable_pi_apply b).comp measurable_snd
  rw [Measure.map_map h5 (ht.prodMk h1)] at h4
  refine Eq.trans ?_ (h4.trans ?_)
  · rfl
  · have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi fun _ : ℕ => μ) ht.aemeasurable).2 inferInstance
    rw [show (fun p : (ℕ → Fin (r+1)) × (Fin (r+1) → ℕ → Fin (n+1)) => p.2 b) = (fun q => q b) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply b) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval (fun b => Measure.infinitePi fun _ : ℕ => cond μ {a | tag a = b}) b

theorem slot_mass {k n : ℕ} (hn : n < k) : seedLaw {r | slot k r = n} = (k : ℝ≥0∞)⁻¹ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h : {r | slot k r = n} ∩ Ico 0 1 = Ico ((n : ℝ) / k) ((n + 1) / k) := by
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico]
    have key : 0 ≤ r → r < 1 → (slot k r = n ↔ (n : ℝ) / k ≤ r ∧ r < (n + 1) / k) := fun h0 h1 => by
      have h2 : ⌊r * k⌋₊ < k := (Nat.floor_lt (by positivity)).2 (by nlinarith)
      rw [slot_eq (by omega), Nat.mod_eq_of_lt h2, Nat.floor_eq_iff (by positivity), div_le_iff₀ hk, lt_div_iff₀ hk]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact (key h2 h3).1 h1
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ r := le_trans (by positivity) h1
      have h4 : r < 1 := h2.trans_le ((div_le_one hk).2 (by exact_mod_cast hn))
      exact ⟨(key h3 h4).2 ⟨h1, h2⟩, h3, h4⟩
  unfold seedLaw
  rw [Measure.restrict_apply' measurableSet_Ico, h, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div,
    ENNReal.ofReal_inv_of_pos hk, ENNReal.ofReal_natCast]

theorem uniform_image {n : ℕ} {T : Set (Fin (n+1))} {g : Fin (n+1) → ℕ} (hg : Function.Injective g) :
    (uniformOn T).map g = uniformOn (g '' T) := by
  refine Measure.ext_of_singleton fun t => ?_
  rw [Measure.map_apply (measurable_of_finite g) (measurableSet_singleton t), uniformOn, uniformOn,
    cond_apply .of_discrete, cond_apply .of_discrete, Measure.count_injective_image hg]
  congr 1
  rw [← Measure.count_injective_image hg (T ∩ g ⁻¹' {t}), image_inter_preimage]

/-- **The thinned list.** -/
theorem seen_law {k ρ s : ℕ} (hs : s < k) {Z : Set ℕ} (hne : {t | t < k ∧ (t + s) % k ∈ Z}.Nonempty) :
    Measurable (seenList k ρ s Z) ∧ (Measure.infinitePi fun _ : ℕ => seedLaw).map (seenList k ρ s Z) =
      P1663.slotsLaw (uniformOn {t | t < k ∧ (t + s) % k ∈ Z}) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hk : 0 < n + 1 := by omega
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  let f : ℝ → Fin (n+1) := fun r => ⟨slot (n+1) r, slot_lt hk r⟩
  let g : Fin (n+1) → ℕ := fun a => rel (n+1) s ((a.val + ρ) % (n+1))
  let T : Set (Fin (n+1)) := {a | (a.val + ρ) % (n+1) ∈ Z}
  have hf : Measurable f := by
    refine measurable_to_countable' fun a => ?_
    have : f ⁻¹' {a} = {r | slot (n+1) r = a.val} := by ext r; simp [f, Fin.ext_iff]
    rw [this]; exact P956.slot_measurable (n+1) (measurableSet_singleton a.val)
  let μ := seedLaw.map f
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hμ : ∀ a, μ {a} = ((n+1 : ℕ) : ℝ≥0∞)⁻¹ := fun a => by
    rw [Measure.map_apply hf (measurableSet_singleton a)]
    have : f ⁻¹' {a} = {r | slot (n+1) r = a.val} := by ext r; simp [f, Fin.ext_iff]
    rw [this]; exact slot_mass a.isLt
  have hμ' : μ = uniformOn univ := by
    refine Measure.ext_of_singleton fun a => ?_
    rw [hμ, uniformOn, cond_apply .univ, univ_inter, Measure.count_singleton, mul_one, Measure.count_univ]
    simp
  -- the two rotations are bijections of the slots
  have hg : Function.Injective g := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have h1 : (a.val + ρ + (n + 1 - s)) % (n+1) = (b.val + ρ + (n + 1 - s)) % (n+1) := by
      simpa only [g, rel, Nat.mod_add_mod] using hab
    have h2 : a.val % (n+1) = b.val % (n+1) := by
      have h3 : a.val + ρ + (n + 1 - s) ≡ b.val + ρ + (n + 1 - s) [MOD n+1] := h1
      exact Nat.ModEq.add_right_cancel' ρ (Nat.ModEq.add_right_cancel' (n + 1 - s) h3)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    exact Fin.ext h2
  have hback : ∀ a : Fin (n+1), g a < n + 1 ∧ (g a + s) % (n+1) = (a.val + ρ) % (n+1) := fun a => by
    refine ⟨Nat.mod_lt _ hk, ?_⟩
    change (((a.val + ρ) % (n+1) + (n + 1 - s)) % (n+1) + s) % (n+1) = _
    rw [Nat.mod_add_mod, show (a.val + ρ) % (n+1) + (n + 1 - s) + s = (a.val + ρ) % (n+1) + (n+1) by omega,
      Nat.add_mod_right, Nat.mod_mod]
  have himg : g '' T = {t | t < n + 1 ∧ (t + s) % (n+1) ∈ Z} := by
    have hsurj : ∀ t < n + 1, ∃ a, g a = t := fun t ht => by
      have h1 : Function.Injective fun a : Fin (n+1) => (⟨g a, (hback a).1⟩ : Fin (n+1)) := fun a b h => hg (congrArg Fin.val h)
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.1 h1 ⟨t, ht⟩
      exact ⟨a, congrArg Fin.val ha⟩
    ext t
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hback a).1, by rw [(hback a).2]; exact ha⟩
    · rintro ⟨ht, hZ⟩
      obtain ⟨a, rfl⟩ := hsurj t ht
      exact ⟨a, by rw [(hback a).2] at hZ; exact hZ, rfl⟩
  have hT : T.Nonempty := by rw [← himg] at hne; exact hne.of_image
  obtain ⟨m1, m2⟩ := thin_law μ (fun a => by rw [hμ]; simp) hT
  have hgm : Measurable g := measurable_of_finite g
  have hfm : Measurable fun (r : ℕ → ℝ) j => f (r j) := measurable_pi_iff.2 fun j => hf.comp (measurable_pi_apply j)
  have hgg : Measurable fun (a : ℕ → Fin (n+1)) j => g (a j) := measurable_pi_iff.2 fun j => hgm.comp (measurable_pi_apply j)
  have he : seenList (n+1) ρ s Z = (fun (a : ℕ → Fin (n+1)) j => g (a j)) ∘
      (fun u m => u (Nat.nth (fun j => u j ∈ T) m)) ∘ fun r j => f (r j) := rfl
  have : IsProbabilityMeasure (cond μ T) := cond_isProbabilityMeasure fun h => by
    obtain ⟨a, ha⟩ := hT
    have := measure_mono_null (singleton_subset_iff.2 ha) h
    rw [hμ] at this; simp at this
  refine ⟨he ▸ hgg.comp (m1.comp hfm), ?_⟩
  rw [he, ← Measure.map_map hgg (m1.comp hfm), ← Measure.map_map m1 hfm,
    Measure.infinitePi_map_pi (fun _ : ℕ => seedLaw) (fun _ => hf), m2, Measure.infinitePi_map_pi _ (fun _ => hgm)]
  have hc : cond μ T = uniformOn T := by
    rw [hμ', uniformOn, uniformOn, cond_cond_eq_cond_inter' .univ .of_discrete (Measure.count_apply_lt_top.2 finite_univ).ne,
      univ_inter]
  rw [hc, uniform_image hg, himg]
  rfl

end CriticalFK.P1726
