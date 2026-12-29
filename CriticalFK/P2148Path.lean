import CriticalFK.P2110Arcs

/-! P2148, part 1 (topology of paths): two paths which run around once; every inner point of an arc of the first is a point of the second; arcs which are the same set have proportional lengths; the direction is not reversed.
Then the places on the arc correspond by one increasing affine map (`arc_partner`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace CriticalFK.P2148
open P2110 (Once)

variable {ρ ρ' : ℝ → ST1.Sphere}

/-- The place on the second path is a continuous function of the place on the first one. -/
theorem place_cont (hc : ContinuousOn ρ (Icc 0 1)) (hc' : ContinuousOn ρ' (Icc 0 1)) (h' : Once ρ') {φ ψ : ℝ} (h0 : 0 ≤ φ) (h2 : ψ ≤ 1) {g : ℝ → ℝ}
    (hg : ∀ T ∈ Ioo φ ψ, g T ∈ Ioo (0 : ℝ) 1 ∧ ρ' (g T) = ρ T) : ContinuousOn g (Ioo φ ψ) := by
  have hsub : Ioo φ ψ ⊆ Icc (0 : ℝ) 1 := fun T hT => ⟨h0.trans hT.1.le, hT.2.le.trans h2⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hK : IsCompact (ρ' '' (Icc 0 1 ∩ C)) := (isCompact_Icc.inter_right hC).image_of_continuousOn (hc'.mono inter_subset_left)
  obtain ⟨F, hF, e⟩ := (continuousOn_iff_isClosed.1 (hc.mono hsub)) _ hK.isClosed
  refine ⟨F, hF, ?_⟩
  rw [← e]
  ext T
  constructor
  · rintro ⟨h1, hT⟩
    exact ⟨⟨g T, ⟨Ioo_subset_Icc_self (hg T hT).1, h1⟩, (hg T hT).2⟩, hT⟩
  · rintro ⟨⟨S, ⟨h1, h3⟩, h4⟩, hT⟩
    refine ⟨?_, hT⟩
    show g T ∈ C
    rw [h' _ (hg T hT).1 S h1 ((hg T hT).2.trans h4.symm)]; exact h3

/-- **Two arcs.** -/
theorem arc_partner (hc : ContinuousOn ρ (Icc 0 1)) (hc' : ContinuousOn ρ' (Icc 0 1)) (h : Once ρ) (h' : Once ρ') {φ ψ κ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ 1)
    (hsub : ∀ T ∈ Ioo φ ψ, ∃ T' ∈ Ioo (0 : ℝ) 1, ρ' T' = ρ T)
    (hlen : ∀ S T S' T' : ℝ, φ < S → S < T → T < ψ → 0 < S' → S' < T' → T' < 1 → ρ '' Icc S T = ρ' '' Icc S' T' → T' - S' = κ * (T - S))
    (hdir : ∀ S T c : ℝ, φ < S → S < T → T < ψ → ¬ ∀ u ∈ Ioo S T, c - κ * u ∈ Ioo (0 : ℝ) 1 ∧ ρ' (c - κ * u) = ρ u) :
    ∃ d, ∀ T ∈ Icc φ ψ, κ * T + d ∈ Icc (0 : ℝ) 1 ∧ ρ' (κ * T + d) = ρ T := by
  choose! g g1 g2 using hsub
  have hg : ∀ T ∈ Ioo φ ψ, g T ∈ Ioo (0 : ℝ) 1 ∧ ρ' (g T) = ρ T := fun T hT => ⟨g1 T hT, g2 T hT⟩
  have cg := place_cont hc hc' h' h0 h2 hg
  have inU : ∀ {T}, T ∈ Ioo φ ψ → T ∈ Ioo (0 : ℝ) 1 := fun hT => ⟨h0.trans_lt hT.1, hT.2.trans_le h2⟩
  have ig : InjOn g (Ioo φ ψ) := fun S hS T hT e => h S (inU hS) T (Ioo_subset_Icc_self (inU hT)) (by rw [← g2 S hS, ← g2 T hT, e])
  -- arcs go to arcs
  have img : ∀ {S T}, S ∈ Ioo φ ψ → T ∈ Ioo φ ψ → S < T → Icc S T ⊆ Ioo φ ψ := fun hS hT _ u hu => ⟨hS.1.trans_le hu.1, hu.2.trans_lt hT.2⟩
  have im : ∀ {S T}, S ∈ Ioo φ ψ → T ∈ Ioo φ ψ → S < T → ρ '' Icc S T = ρ' '' (g '' Icc S T) := fun hS hT hlt => by
    rw [image_image]; exact image_congr fun u hu => (g2 u (img hS hT hlt hu)).symm
  obtain ⟨m, hm⟩ := exists_between h1
  have aff : ∃ d, ∀ T ∈ Ioo φ ψ, g T = κ * T + d := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo h1 cg ig with hmono | hanti
    · have key : ∀ S ∈ Ioo φ ψ, ∀ T ∈ Ioo φ ψ, S < T → g T - g S = κ * (T - S) := fun S hS T hT hlt => by
        refine hlen S T _ _ hS.1 hlt hT.2 (g1 S hS).1 (hmono hS hT hlt) (g1 T hT).2 ?_
        rw [im hS hT hlt]; congr 1
        refine Subset.antisymm ?_ (intermediate_value_Icc hlt.le (cg.mono (img hS hT hlt)))
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hmono.monotoneOn hS (img hS hT hlt hu) hu.1, hmono.monotoneOn (img hS hT hlt hu) hT hu.2⟩
      refine ⟨g m - κ * m, fun T hT => ?_⟩
      rcases lt_trichotomy T m with k | rfl | k
      · linarith [key T hT m hm k]
      · ring
      · linarith [key m hm T hT k]
    · exfalso
      have key : ∀ S ∈ Ioo φ ψ, ∀ T ∈ Ioo φ ψ, S < T → g S - g T = κ * (T - S) := fun S hS T hT hlt => by
        refine hlen S T _ _ hS.1 hlt hT.2 (g1 T hT).1 (hanti hS hT hlt) (g1 S hS).2 ?_
        rw [im hS hT hlt]; congr 1
        refine Subset.antisymm ?_ (intermediate_value_Icc' hlt.le (cg.mono (img hS hT hlt)))
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hanti.antitoneOn (img hS hT hlt hu) hT hu.2, hanti.antitoneOn hS (img hS hT hlt hu) hu.1⟩
      obtain ⟨n, hn1, hn2⟩ := exists_between hm.2
      refine hdir m n (g m + κ * m) hm.1 hn1 hn2 fun u hu => ?_
      have hu' : u ∈ Ioo φ ψ := ⟨hm.1.trans hu.1, hu.2.trans hn2⟩
      have e : g m + κ * m - κ * u = g u := by linarith [key m hm u hu' hu.1]
      rw [e]; exact hg u hu'
  obtain ⟨d, hd⟩ := aff
  have hin : ∀ T ∈ Icc φ ψ, κ * T + d ∈ Icc (0 : ℝ) 1 := by
    have : Icc φ ψ ⊆ (fun T => κ * T + d) ⁻¹' Icc 0 1 := by
      rw [← closure_Ioo h1.ne]
      refine closure_minimal (fun T hT => ?_) (isClosed_Icc.preimage (by fun_prop))
      rw [mem_preimage, ← hd T hT]; exact Ioo_subset_Icc_self (g1 T hT)
    exact this
  refine ⟨d, fun T hT => ⟨hin T hT, ?_⟩⟩
  have c1 : ContinuousOn (fun T => ρ' (κ * T + d)) (Icc φ ψ) := hc'.comp (by fun_prop) hin
  have c2 : ContinuousOn ρ (Icc φ ψ) := hc.mono (Icc_subset_Icc h0 h2)
  have e : EqOn (fun T => ρ' (κ * T + d)) ρ (Ioo φ ψ) := fun T hT => by
    show ρ' (κ * T + d) = ρ T
    rw [← hd T hT]; exact g2 T hT
  exact e.of_subset_closure c1 c2 Ioo_subset_Icc_self (closure_Ioo h1.ne).ge hT

end CriticalFK.P2148
