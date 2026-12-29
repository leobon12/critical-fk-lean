import CriticalFK.P584Shell
import CriticalFK.P404Irregular

/-! P584: the charges of one level, and their sum over all levels (p.210). -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P584
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}
  {D : EqualityData (d + w.links) w.links}

/-- Irregular nodes are at most the irregular boxes. -/
theorem irregular_nodes {n : ℕ} (F : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R)
    (U : ℝ) (j : ℕ) : ((F.nodes (s.r j) j).filter fun v => ¬ F.Regular (s.r j) s.R j v).card ≤
      (F.irregularBoxes s U j).card := by
  obtain ⟨ν, hν⟩ := P404.exists_boxNode F (P404.r_pos hT hR j) U
  have h : ((F.nodes (s.r j) j).filter fun v => ¬ F.Regular (s.r j) s.R j v).image some ⊆
      (F.irregularBoxes s U j).image ν := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv1
    exact Finset.mem_image.2 ⟨_, (P404.mem_irregular F s U j _).2
      ⟨e, (Finset.mem_filter.1 he).2, hv2, rfl⟩, hν e⟩
  calc _ = _ := (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := (Finset.card_le_card h).trans Finset.card_image_le

/-- At most two regular nodes of one level have a window which leaves the timeline. -/
theorem outside_nodes (h : Graph (f := f) D) (hR : 2 ≤ f.scales.R) (hT : 0 < f.scales.T)
    (j : ℕ) (S : Finset (Fin (d + w.links))) :
    (S.filter fun v => Outside (f := f) D j v).card ≤ 2 := by
  have hr := P404.r_pos hT hR j
  let side : Fin (d + w.links) → Bool := fun v =>
    decide (∃ e, D.leaves.center (f.scales.r j) f.scales.R j v = some e ∧
      (D.leaves.time e : ℝ) < f.scales.r j)
  refine (Finset.card_le_card_of_injOn side (t := (Finset.univ : Finset Bool))
    (fun _ _ => by simp) ?_).trans (by simp)
  intro u hu v hv huv
  obtain ⟨e, he, hwe⟩ := (Finset.mem_filter.1 hu).2
  obtain ⟨g, hg, hwg⟩ := (Finset.mem_filter.1 hv).2
  have key : ∀ x, (¬ ∀ q ∈ S22.testWindow (D.leaves.time x) (f.scales.r j),
      0 ≤ q ∧ q ≤ f.horizon) → ¬ (D.leaves.time x : ℝ) < f.scales.r j →
      (f.horizon : ℝ) - f.scales.r j < D.leaves.time x := by
    intro x hx hlt
    by_contra hcon
    refine hx fun q hq => ?_
    obtain ⟨h1, h2⟩ := P587.mem_window.1 hq
    have h3 : (0:ℝ) ≤ q := by linarith
    have h4 : (q:ℝ) ≤ f.horizon := by linarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  obtain ⟨heu, hre⟩ := P583.center_some he
  obtain ⟨hgv, hrg⟩ := P583.center_some hg
  have hb : ∀ x, (0:ℝ) ≤ D.leaves.time x ∧ (D.leaves.time x : ℝ) ≤ f.horizon := fun x =>
    ⟨by exact_mod_cast (h.time x).1, by exact_mod_cast (h.time x).2⟩
  have hclose : |(D.leaves.time e : ℝ) - D.leaves.time g| ≤ 8 * f.scales.r j := by
    have hside : ((D.leaves.time e : ℝ) < f.scales.r j ↔ (D.leaves.time g : ℝ) < f.scales.r j) := by
      have h1 := decide_eq_decide.1 huv
      simp only [he, hg, Option.some.injEq, exists_eq_left'] at h1
      exact h1
    have h1 := hb e
    have h2 := hb g
    by_cases hlt : (D.leaves.time e : ℝ) < f.scales.r j
    · have := hside.1 hlt
      rw [abs_le]; constructor <;> linarith
    · have h3 := key e hwe hlt
      have h4 := key g hwg fun hc => hlt (hside.2 hc)
      rw [abs_le]; constructor <;> linarith
  rw [← heu, ← hgv]
  exact P404.node_of_close D.leaves _ e g hclose

theorem imprecise_nodes (j : ℕ) (S : Finset (Fin (d + w.links))) :
    (S.filter fun v => ImpreciseEnd (f := f) D j v).card ≤ 2 * (D.imprecise f.scales j).card := by
  have h : (S.filter fun v => ImpreciseEnd (f := f) D j v) ⊆
      (D.imprecise f.scales j).image (fun a => D.leaves.node (f.scales.r j) (D.row a).source) ∪
      (D.imprecise f.scales j).image (fun a => D.leaves.node (f.scales.r j) (D.row a).target) := by
    intro v hv
    obtain ⟨a, ha, h | h⟩ := (Finset.mem_filter.1 hv).2
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, h⟩)
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add Finset.card_image_le Finset.card_image_le

/-- Everything which the tests of one node pay. -/
def supply (lambda θ : ℝ) (D : EqualityData (d + w.links) w.links) (v : Fin (d + w.links))
    (j : ℕ) : ℝ :=
  if (AddressFrame.testOf (f := f) D v j).isSome then
    payOf lambda θ (AddressFrame.testOf (f := f) D v j) +
      lambda / 2 * (if (extra (f := f) D v j).isSome then 1 else 0) else 0

abbrev covered (f : AddressFrame d) (w : TagTable d f.scales.J)
    (D : EqualityData (d + w.links) w.links) (j : ℕ) : Finset (Fin (d + w.links)) :=
  coveredSingletons D f.scales j fun _ => coveredAt f.scales f.aPlus f.bMinus
    f.stride f.omission f.phase (f.failed w) j

theorem covered_sub {j : ℕ} {v : Fin (d + w.links)} (h : v ∈ covered f w D j) :
    v ∈ D.singletons (f.scales.r j) j := (Finset.mem_filter.1 h).1

theorem pay_nonneg {lambda θ : ℝ} (hl : 0 < lambda) (hθ : 0 < θ)
    (t : Option (S22.ShellTest (d + w.links))) : 0 ≤ payOf lambda θ t := by
  rcases t with _ | t
  · exact le_rfl
  · simp only [payOf]; split_ifs <;> positivity

/-- One node: its charge is paid, or it is one of the exceptions. -/
theorem node_pays (h : Graph (f := f) D) (hw : f.Proper w) (hR : 2 ≤ f.scales.R)
    (hT : 0 < f.scales.T) {lambda θ : ℝ} (hl : 0 < lambda) (hl2 : lambda < 1/2)
    (hθ : 2 * lambda < θ) {j : ℕ} {v : Fin (d + w.links)}
    (hv : v ∈ D.leaves.nodes (f.scales.r j) j) :
    (if v ∈ D.singletons (f.scales.r j) j then 0 else lambda) +
      (if v ∈ covered f w D j then 3/2 * lambda else 0) ≤
    supply (f := f) lambda θ D v j +
      3/4 * (if ¬ D.leaves.Regular (f.scales.r j) f.scales.R j v then 1 else 0) +
      3/4 * (if Outside (f := f) D j v then 1 else 0) +
      1/2 * (if ImpreciseEnd (f := f) D j v then 1 else 0) := by
  have hsup : 0 ≤ supply (f := f) lambda θ D v j := by
    unfold supply
    split_ifs with h1 h2
    · have := pay_nonneg hl (by linarith : 0 < θ) (AddressFrame.testOf (f := f) D v j); linarith
    · have := pay_nonneg hl (by linarith : 0 < θ) (AddressFrame.testOf (f := f) D v j); linarith
    · exact le_rfl
  have i1 : (0:ℝ) ≤ if ¬ D.leaves.Regular (f.scales.r j) f.scales.R j v then 1 else 0 := by
    split_ifs <;> norm_num
  have i2 : (0:ℝ) ≤ if Outside (f := f) D j v then 1 else 0 := by split_ifs <;> norm_num
  have i3 : (0:ℝ) ≤ if ImpreciseEnd (f := f) D j v then 1 else 0 := by split_ifs <;> norm_num
  have hdem : (if v ∈ D.singletons (f.scales.r j) j then 0 else lambda) +
      (if v ∈ covered f w D j then 3/2 * lambda else 0) ≤ 3/4 := by
    by_cases hs : v ∈ D.singletons (f.scales.r j) j
    · rw [ite_eq_left hs]; split_ifs <;> linarith
    · rw [ite_eq_right hs, ite_eq_right fun hc => hs (covered_sub hc)]; linarith
  by_cases hreg : D.leaves.Regular (f.scales.r j) f.scales.R j v
  swap
  · rw [ite_eq_left hreg]; linarith
  obtain ⟨e, he, -, -⟩ := P405.center_spec D.leaves _ _ _ _ hreg
  by_cases hwin : ∀ q ∈ S22.testWindow (D.leaves.time e) (f.scales.r j), 0 ≤ q ∧ q ≤ f.horizon
  swap
  · have ho : Outside (f := f) D j v := ⟨e, he, hwin⟩
    rw [ite_eq_left ho]; linarith
  have hnone : AddressFrame.testOf (f := f) D v j = none →
      payOf lambda θ (AddressFrame.testOf (f := f) D v j) = 0 := fun hn => by rw [hn]; rfl
  by_cases hs : v ∈ D.singletons (f.scales.r j) j
  · rw [ite_eq_left hs]
    by_cases hc : v ∈ covered f w D j
    · rw [ite_eq_left hc]
      have hp := singleton_pays h hw hR hT hl hθ hc he hwin
      have hsome : (AddressFrame.testOf (f := f) D v j).isSome := by
        rw [Option.isSome_iff_ne_none]
        intro hn
        rw [hnone hn] at hp
        split_ifs at hp <;> linarith
      have : supply (f := f) lambda θ D v j = _ := ite_eq_left hsome
      rw [this]; linarith
    · rw [ite_eq_right hc]; linarith
  · rw [ite_eq_right hs, ite_eq_right fun hc => hs (covered_sub hc)]
    by_cases hi : ImpreciseEnd (f := f) D j v
    · rw [ite_eq_left hi]; linarith
    · have hp := wall_pays (lambda := lambda) (θ := θ) hv hs he hwin hi
      have hsome : (AddressFrame.testOf (f := f) D v j).isSome := by
        rw [Option.isSome_iff_ne_none]
        intro hn
        rw [hnone hn] at hp
        linarith
      have : supply (f := f) lambda θ D v j = _ := ite_eq_left hsome
      rw [this]
      split_ifs <;> linarith

theorem singletons_sub (r : ℝ) (j : ℕ) : D.singletons r j ⊆ D.leaves.nodes r j := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv).1
  exact (component_spec D r j hu).1

/-- One level. -/
theorem level_pays (h : Graph (f := f) D) (hw : f.Proper w) (hR : 2 ≤ f.scales.R)
    (hT : 0 < f.scales.T) {lambda θ : ℝ} (hl : 0 < lambda) (hl2 : lambda < 1/2)
    (hθ : 2 * lambda < θ) (U : ℝ) (j : ℕ) :
    lambda * D.v (f.scales.r j) j + 3/2 * lambda * (covered f w D j).card ≤
      ∑ v ∈ D.leaves.nodes (f.scales.r j) j, supply (f := f) lambda θ D v j +
      3/4 * (D.leaves.irregularBoxes f.scales U j).card + 3/2 +
      (D.imprecise f.scales j).card := by
  have hsum := Finset.sum_le_sum fun v hv => node_pays h hw hR hT hl hl2 hθ (j := j) (v := v) hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hsum
  have h1 : ∑ v ∈ D.leaves.nodes (f.scales.r j) j,
      (if v ∈ D.singletons (f.scales.r j) j then 0 else lambda) =
      lambda * D.v (f.scales.r j) j := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (singletons_sub _ _)]
    rfl
  have h2 : ∑ v ∈ D.leaves.nodes (f.scales.r j) j,
      (if v ∈ covered f w D j then 3/2 * lambda else 0) =
      3/2 * lambda * (covered f w D j).card := by
    have hsub : covered f w D j ⊆ D.leaves.nodes (f.scales.r j) j :=
      (Finset.filter_subset _ _).trans (singletons_sub _ _)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  rw [h1, h2] at hsum
  have e1 : (((D.leaves.nodes (f.scales.r j) j).filter fun v =>
      ¬ D.leaves.Regular (f.scales.r j) f.scales.R j v).card : ℝ) ≤
      (D.leaves.irregularBoxes f.scales U j).card := by
    exact_mod_cast irregular_nodes D.leaves f.scales hT hR U j
  have e2 : (((D.leaves.nodes (f.scales.r j) j).filter fun v =>
      Outside (f := f) D j v).card : ℝ) ≤ 2 := by
    exact_mod_cast outside_nodes h hR hT j _
  have e3 : (((D.leaves.nodes (f.scales.r j) j).filter fun v =>
      ImpreciseEnd (f := f) D j v).card : ℝ) ≤ 2 * (D.imprecise f.scales j).card := by
    exact_mod_cast imprecise_nodes j _
  linarith

end CriticalFK.P584
