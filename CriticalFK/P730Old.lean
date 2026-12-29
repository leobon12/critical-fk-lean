import CriticalFK.P730Site

/-! P730, part 4: the old bank of an odd disk is visited before the last time at the first mark, and never after it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P730
open P25 S44 P468

theorem ray_apart {s : Side} {x : ℝ} (hx : x ∈ s.ray) : realPt x ∉ closure s.opp.physicalRay := by
  intro h
  have ho : IsOpen (IGBlueprint.pt '' {w : ℂ | 0 < s.sign * w.re}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨_, ⟨w, hw, rfl⟩, y, hy, he⟩ := mem_closure_iff.1 h _ ho ⟨(x : ℂ), hx, rfl⟩
  have he' : (y : ℂ) = w := OnePoint.coe_injective he
  have h1 : 0 < s.sign * w.re := hw
  have h2 : 0 < s.opp.sign * y := hy
  rw [← he', Complex.ofReal_re] at h1
  cases s <;> simp [Side.sign, Side.opp] at h1 h2 <;> linarith

theorem not_half_real {x : ℂ} (h : IGBlueprint.pt x ∈ frontier half) : x ∉ H := fun hx => by
  rw [N1_2.isRegion_half.1.frontier_eq] at h
  exact h.2 ⟨x, hx, rfl⟩

variable {ω : Om} {ψ : HField} {g : S05.Geometry} {s : Side} {σ : List ℕ} {k : ℕ} (S : Site ω ψ g s σ k)
include S

/-- The old bank of an odd bead is on the line, or on one loop which the trunk meets. -/
theorem Site.old_bank : (bt ω s σ '' closure s.physicalRay ⊆ frontier half) ∨
    ∃ n, Met ψ n ∧ ∀ z, IGBlueprint.pt z ∈ bt ω s σ '' closure s.physicalRay → z ∈ ring ψ n := by
  obtain ⟨hm, hg, hp, -, -, -, hσ, hodd, ho⟩ := S
  replace ho := ho.1
  have hsub : closure s.physicalRay ⊆ closure half := closure_minimal ray_closure isClosed_closure
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons j τ =>
    by_cases hτ : τ = []
    · left
      subst τ
      have hk : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s []) := by
        simpa [beadAddress] using ho
      have hoks := bead_child_occupied hk
      have hb := hoks.1.1.2.2.2.2.2.1
      simp only [Pocket.base, bank, hoks.1.2.1] at hb
      have hbank : bt ω s [j] '' s.physicalRay ⊆ frontier half := by
        rw [bt, beadAddress, ite_eq_left rfl, bead_child_chart, kd_eq hoks, image_comp]
        change id '' (_ '' _) ⊆ _
        rw [image_id]
        refine hb.trans fun z hz => ?_
        rw [N1_2.isRegion_half.1.frontier_eq]
        exact ⟨ray_closure hz, fun h => S12G.shore_not_half (subset_closure hz) h⟩
      have hc := ((cuttingTree_ok.gd (beadAddress s [j]) ω).cont.mono hsub).image_closure
      exact hc.trans (closure_minimal hbank isClosed_frontier)
    · right
      have hk : ω ∈ cuttingTree.ex ((s.opp, j) :: beadAddress s τ) := by
        simpa only [beadAddress, ite_eq_right hτ] using ho
      have hoks := bead_child_occupied hk
      have hτEven : Even τ.length := by
        simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd, not_not] using hodd
      obtain ⟨i, hi⟩ := exists_old_disk hg hp hk.1
      have hbank : bt ω s (j :: τ) '' s.physicalRay ⊆
          frontier (cuttingTree.cs ((s, i) :: beadAddress s τ) ω) := by
        rw [bt, beadAddress, ite_eq_right hτ, bead_child_chart, kd_eq hoks, image_comp,
          old_disk_frontier hτ hg hi]
        apply image_mono
        have hb := hoks.1.1.2.2.2.2.2.2.2.1
        have hs : s.opp.opp = s := by cases s <;> rfl
        simp only [bank, hoks.1.2.1, hs] at hb
        rw [hb]
        exact (N9_8.openTrace_part_subset _ _ _).trans subset_union_left
      have hc := ((cuttingTree_ok.gd (beadAddress s (j :: τ)) ω).cont.mono hsub).image_closure
      obtain ⟨n, hn, hd, -⟩ := even_old_met hm hg hp hτ hτEven hi
      refine ⟨n, hn, fun z hz => ?_⟩
      rw [ring, hd]
      exact (pt_frontier_cs _ _).1 (closure_minimal hbank isClosed_frontier (hc hz))

variable {r u : ℝ≥0} (P : Place ω ψ s σ r) (L : Last g r u)
include P L

/-- **The old bank is old, and the later path does not touch it.** -/
theorem Site.hold {x : ℝ} (hx : x ∈ s.ray) :
    (localCoord (ct ω s σ k) x ∉ H ∨ localCoord (ct ω s σ k) x ∈ g.full '' Icc 0 u) ∧
      ∀ t, u ≤ t → g.full t ≠ localCoord (ct ω s σ k) x := by
  have hbar : (x : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
  have hmem : IGBlueprint.pt (localCoord (ct ω s σ k) x) ∈ bt ω s σ '' s.physicalRay := by
    rw [← S.fin hbar]; exact S.old hx
  have hmem' := image_mono (f := bt ω s σ) subset_closure hmem
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h : 0 < s.sign * (0 : ℝ) := hx
    simp at h
  have hgd := cuttingTree_ok.gd (beadAddress s σ) ω
  have htrunk : ∀ c, trunkAt ψ c ≠ localCoord (ct ω s σ k) x := fun c hc => by
    obtain ⟨y, hy, he⟩ := hmem
    have h1 : IGBlueprint.pt (trunkAt ψ c) ∈ closure (bt ω s σ '' half) := by
      rw [hc, ← he, hgd.closure_image subset_closure]
      exact mem_image_of_mem _ (ray_closure hy)
    obtain ⟨z, hz, hze⟩ := (P.bank c h1).2
    have h2 : z = y := hgd.inj (closure_minimal ray_closure isClosed_closure hz) (ray_closure hy)
      (hze.trans ((congrArg IGBlueprint.pt hc).trans he.symm))
    subst z
    obtain ⟨v, hv, rfl⟩ := hy
    exact ray_apart hv hz
  have hlater : ∀ (h : ∀ m, Met ψ m → r < contact ψ m → localCoord (ct ω s σ k) x ∉ ring ψ m),
      ∀ t, u ≤ t → g.full t ≠ localCoord (ct ω s σ k) x := fun h t ht he => by
    rcases ht.eq_or_lt with rfl | ht
    · exact htrunk r ((L.tip S.tour).symm.trans he)
    · rcases L.future S.tour ht with ⟨c, -, hc⟩ | ⟨m, hm, hc, hr⟩
      · exact htrunk c (hc.symm.trans he)
      · exact h m hm hc (he ▸ hr)
  rcases S.old_bank with h | ⟨n, hn, h⟩
  · have hr := not_half_real (h hmem')
    exact ⟨Or.inl hr, hlater fun m hm _ h' => hr (S.ring_sub hm h')⟩
  · have hc : contact ψ n ≤ r := by
      apply contact_le
      apply h
      rw [P.tip]
      exact mem_image_of_mem _ (ChartChoice.zero_mem_closure_ray s)
    refine ⟨Or.inr (L.done S.tour hn hc (h _ hmem')), hlater fun m hm hm' h' => ?_⟩
    have hne : n ≠ m := by rintro rfl; exact hm'.not_ge hc
    exact disjoint_left.1 (S.dis n m hn hm hne) (h _ hmem') h'

omit P in
theorem Site.once {t : ℝ≥0} (ht : u < t) : g.full t ≠ g.full u := by
  rw [L.tip S.tour]
  intro he
  rcases L.future S.tour ht with ⟨c, hc, h⟩ | ⟨m, -, hc, h⟩
  · exact hc.ne (trunk_inj S.good (h.symm.trans he)).symm
  · exact hc.not_ge (contact_le (he ▸ h))

end CriticalFK.P730

#print axioms CriticalFK.P730.Site.hold
#print axioms CriticalFK.P730.Site.once
