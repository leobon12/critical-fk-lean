import MoT.Pf.S01_M10

/-!
# Extending a prescribed matching of sphere tilings

This refines the proof of `MoT.Pf.S01_M10.homeomorph_aux`: the initial matching is
prescribed, and the resulting homeomorphism stays in its closed-face correspondence.
The existing proof only states existence of some homeomorphism and discards this control.
-/

open Set Function Topology Metric MoT.Top.Moore MoT.Pf.S01_M10

namespace CriticalFK.F06

/-- Extend an existing tiling correspondence, preserving its closed-face control. -/
theorem extend_tiling_match {X Y : Type*} [MetricSpace X] [MetricSpace Y] (hX : SphereLike X)
    (hY : SphereLike Y) (a₀ : Stage X Y) :
    ∃ H : X ≃ₜ Y, ∀ x, (x, H x) ∈ a₀.near := by
  have := hX.compact
  have := hY.compact
  have : Nonempty X := by
    have := hX.nontrivial
    infer_instance
  have : Nonempty Y := by
    have := hY.nontrivial
    infer_instance
  have next : ∀ (n : ℕ) (a : Stage X Y), ∃ b : Stage X Y, Ext a.m b.m ∧
      (∀ V ∈ b.𝒯.faces, diam V < 1 / (n + 1)) ∧ ∀ U ∈ b.𝒮.faces, diam U < 1 / (n + 1) :=
    fun n a => exists_stage hX hY a Nat.one_div_pos_of_nat
  choose f hE hdX hdY using next
  set a : ℕ → Stage X Y := fun n => Nat.rec a₀ f n with ha
  have aE : ∀ n, Ext (a n).m (a (n + 1)).m := fun n => hE n (a n)
  -- the same stages seen from `Y`
  have inv : ∀ n, ∃ k : Match (a n).𝒮 (a n).𝒯, Inverse (a n).m k ∧ Inverse k (a n).m :=
    fun n => exists_inverse (a n).m
  choose k hk hk' using inv
  set b : ℕ → Stage Y X := fun n => ⟨(a n).𝒮, (a n).𝒯, k n⟩ with hb
  have bE : ∀ n, Ext (b n).m (b (n + 1)).m := fun n => ext_swap (hk n) (hk (n + 1)) (aE n)
  have swap : ∀ n x y, (x, y) ∈ (a n).near → (y, x) ∈ (b n).near := by
    intro n x y h
    obtain ⟨W, hW, hx, hy⟩ := mem_iUnion₂.1 h
    refine mem_iUnion₂.2 ⟨(a n).m.σ W, (a n).m.bij.mapsTo hW, hy, ?_⟩
    show x ∈ closure ((k n).σ ((a n).m.σ W))
    rw [(hk n).2.1 W hW]
    exact hx
  set G : Set (X × Y) := ⋂ n, (a n).near with hG
  have hclosed : ∀ n, IsClosed (a n).near := fun n =>
    (a n).𝒯.finite.isClosed_biUnion fun _ _ => isClosed_closure.prod isClosed_closure
  have hGc : IsClosed G := isClosed_iInter hclosed
  have hanti : ∀ n, (a (n + 1)).near ⊆ (a n).near := by
    intro n z hz
    obtain ⟨V, hV, h1, h2⟩ := mem_iUnion₂.1 hz
    obtain ⟨W, hW, hVW, hσ⟩ := (aE n).2.2 V hV
    exact mem_iUnion₂.2 ⟨W, hW, closure_mono hVW h1, closure_mono hσ h2⟩
  have meets : ∀ C : Set (X × Y), IsClosed C → (∀ n, ((a n).near ∩ C).Nonempty) →
      ∃ z ∈ G, z ∈ C := by
    intro C hC hne
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (a n).near ∩ C) (fun n => inter_subset_inter_left _ (hanti n)) hne
      ((hclosed 0).inter hC).isCompact fun n => (hclosed n).inter hC
    exact ⟨z, mem_iInter.2 fun n => (mem_iInter.1 hz n).1, (mem_iInter.1 hz 0).2⟩
  have exY : ∀ x : X, ∃ y, (x, y) ∈ G := by
    intro x
    obtain ⟨z, hz, hzx⟩ := meets (Prod.fst ⁻¹' {x}) (isClosed_singleton.preimage continuous_fst)
      fun n => by
        have hcov : x ∈ ⋃ W ∈ (a n).𝒯.faces, closure W := (a n).𝒯.cover.symm ▸ mem_univ x
        obtain ⟨W, hW, hx⟩ := mem_iUnion₂.1 hcov
        obtain ⟨y, hy⟩ := ((a n).𝒮.face _ ((a n).m.bij.mapsTo hW)).2.1.nonempty
        exact ⟨(x, y), mem_iUnion₂.2 ⟨W, hW, hx, subset_closure hy⟩, rfl⟩
    obtain rfl : z.1 = x := hzx
    exact ⟨z.2, hz⟩
  have exX : ∀ y : Y, ∃ x, (x, y) ∈ G := by
    intro y
    obtain ⟨z, hz, hzy⟩ := meets (Prod.snd ⁻¹' {y}) (isClosed_singleton.preimage continuous_snd)
      fun n => by
        have hcov : y ∈ ⋃ U ∈ (a n).𝒮.faces, closure U := (a n).𝒮.cover.symm ▸ mem_univ y
        obtain ⟨U, hU, hy⟩ := mem_iUnion₂.1 hcov
        obtain ⟨W, hW, rfl⟩ := (a n).m.bij.surjOn hU
        obtain ⟨x, hx⟩ := ((a n).𝒯.face W hW).2.1.nonempty
        exact ⟨(x, y), mem_iUnion₂.2 ⟨W, hW, subset_closure hx, hy⟩, rfl⟩
    obtain rfl : z.2 = y := hzy
    exact ⟨z.1, hz⟩
  have uY : ∀ x y y', (x, y) ∈ G → (x, y') ∈ G → y = y' := fun x y y' h h' =>
    unique a aE (fun n => hdY n (a n)) (mem_iInter.1 h) (mem_iInter.1 h')
  have uX : ∀ x x' y, (x, y) ∈ G → (x', y) ∈ G → x = x' := fun x x' y h h' =>
    unique b bE (fun n => hdX n (a n)) (fun n => swap n x y (mem_iInter.1 h n))
      (fun n => swap n x' y (mem_iInter.1 h' n))
  choose φ hφ using exY
  choose ψ hψ using exX
  let e : X ≃ Y :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => uX _ _ _ (hψ (φ x)) (hφ x)
      right_inv := fun y => uY _ _ _ (hφ (ψ y)) (hψ y) }
  have hcont : Continuous e := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have eq : e ⁻¹' C = Prod.fst '' (G ∩ Prod.snd ⁻¹' C) := by
      ext x
      constructor
      · exact fun hx => ⟨(x, φ x), ⟨hφ x, hx⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzC⟩, rfl⟩
        show φ z.1 ∈ C
        rw [uY _ _ _ (hφ z.1) hz]
        exact hzC
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (hGc.inter (hC.preimage continuous_snd))
  exact ⟨hcont.homeoOfEquivCompactToT2, fun x => mem_iInter.1 (hφ x) 0⟩

/-- The metric consequence of a controlled tiling correspondence. -/
theorem close_homeomorph_of_tiling {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : SphereLike X) (hY : SphereLike Y) (G : X → Y) (a : Stage X Y)
    {ε : ℝ} (hcontrol : ∀ x y, (x, y) ∈ a.near → dist y (G x) < ε) :
    ∃ H : X ≃ₜ Y, ∀ x, dist (H x) (G x) < ε := by
  obtain ⟨H, hH⟩ := extend_tiling_match hX hY a
  exact ⟨H, fun x => hcontrol x (H x) (hH x)⟩

end CriticalFK.F06
