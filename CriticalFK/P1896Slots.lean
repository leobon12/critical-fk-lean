import CriticalFK.P1896Leaves
import CriticalFK.P231CallersOf
import CriticalFK.P227Atlas
import CriticalFK.P1868Use

/-! P1896: callers of ONE field with ONE central wall. Domain, kind and side determine the address (`address_inj`), so every canonical caller IS the caller of a
present slot (`slot_of`), and present slots with equal domain, kind and side are equal. Few callers near a bounded window are large (`large_finite`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S10 S11 P223 P214 P202

variable {J : AuxiliaryField}

/-- **Injectivity**, with the conclusion that the addresses are equal (the proof of `P223.caller_inj`). -/
theorem address_inj (hJ : GoodJ J) {d : DepthReader} {r n₁ n₂ : ℕ} {s₁ s₂ : Side} {a₁ a₂ : List ℕ} {W₁ W₂ R : Wall}
    (hR : comparisonWalls J r = some R) (hRp : WallParity false R)
    (h₁ : CallerAt d J r n₁ s₁ a₁ W₁) (h₂ : CallerAt d J r n₂ s₂ a₂ W₂) {i : ℕ} {y : ℂ}
    (hO : points (callerFrom d J r n₁ s₁ a₁).node.domain ∩ (P201.bl i : Set ℂ) =
      points (callerFrom d J r n₂ s₂ a₂).node.domain ∩ (P201.bl i : Set ℂ))
    (hy : y ∈ frontier (points (callerFrom d J r n₁ s₁ a₁).node.domain)) (hyi : y ∈ (P201.bl i : Set ℂ))
    (hf : a₁ = [] ↔ a₂ = []) : n₁ = n₂ ∧ s₁ = s₂ ∧ a₁ = a₂ := by
  have hS := hJ.valid false
  obtain ⟨w₁, m₁⟩ := comparison_parity hJ.valid h₁.wall h₁.parity
  obtain ⟨w₂, m₂⟩ := comparison_parity hJ.valid h₂.wall h₂.parity
  obtain ⟨wR, mR⟩ := comparison_parity hJ.valid hR hRp
  have o₁ : Occurs (walls false J) W₁ := ⟨_, w₁⟩
  have o₂ : Occurs (walls false J) W₂ := ⟨_, w₂⟩
  have oR : Occurs (walls false J) R := ⟨_, wR⟩
  have v₁ := valid_of hS o₁
  have v₂ := valid_of hS o₂
  have p₁ := h₁.present
  have p₂ := h₂.present
  rw [node_eq h₁.wall] at hO hy p₁
  rw [node_eq h₂.wall] at hO p₂
  have f₁ := ok_facts hJ o₁ s₁
  have f₂ := ok_facts hJ o₂ s₂
  have hsub₁ := from_domain_le (baseMean W₁ s₁) (sideWindow W₁ s₁) (baseMean W₁ s₁) (baseField J W₁ s₁) a₁
  have hsub₂ := from_domain_le (baseMean W₂ s₂) (sideWindow W₂ s₂) (baseMean W₂ s₂) (baseField J W₂ s₂) a₂
  obtain ⟨z, hz, hzi⟩ := germ_nonempty hy hyi
  have hz₁ : pt z ∈ W₁.side s₁ := by
    have h' : z ∈ points (sideWindow W₁ s₁) := hsub₁ hz
    rw [P209.points_sideWindow v₁ s₁] at h'; exact h'
  have hz₂ : pt z ∈ W₂.side s₂ := by
    have h := hsub₂ (hO.subset ⟨hz, hzi⟩).1
    have h' : z ∈ points (sideWindow W₂ s₂) := h
    rw [P209.points_sideWindow v₂ s₂] at h'; exact h'
  by_cases hl : W₁.loop = W₂.loop
  · have e := hS.2.1 _ _ _ _ w₁ w₂ hl
    have eW : W₁ = W₂ := by rw [e] at w₁; exact Option.some_injective _ (w₁.symm.trans w₂)
    subst eW
    have es : s₁ = s₂ := by
      rcases P209.side_cases s₁ s₂ with h | h
      · exact h.symm
      · rw [h] at hz₂; exact ((P209.sides v₁ s₁).disj.le_bot ⟨hz₁, hz₂⟩).elim
    subst es
    have ea := same_sweep f₁.2 p₁ p₂ hO hy hyi
    subst ea
    refine ⟨?_, rfl, rfl⟩
    have h3 := hS.2.1 _ _ _ _ w₁ w₂ hl
    omega
  · exfalso
    have tR : wallTrace (comparisonWalls J) r = R.loop.trace := by simp [wallTrace, hR]
    have r₁ : W₁ = R ∨ Disjoint R.loop.trace (W₁.side s₁) := h₁.root.imp
      (fun h => Option.some_injective _ (by rw [← h₁.wall, h, hR])) fun h => tR ▸ h
    have r₂ : W₂ = R ∨ Disjoint R.loop.trace (W₂.side s₂) := h₂.root.imp
      (fun h => Option.some_injective _ (by rw [← h₂.wall, h, hR])) fun h => tR ▸ h
    have hcon : ∀ {W : Wall}, Occurs (walls false J) W → ∀ s, IsPreconnected (points (sideWindow W s)) :=
      fun {W} hW s => by
        rcases P220.sideWindow_dirichlet (valid_of hS hW) (hJ.ok W hW).1 s with h | h
        · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
        · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
    have hle : ∀ {W V : Wall}, W.Valid → V.Valid → ∀ {s t}, V.side t ⊆ W.side s → sideWindow V t ≤ sideWindow W s :=
      fun {W V} hW hV {s t} h x hx => by
        have h' : x ∈ points (sideWindow V t) := hx
        show x ∈ points (sideWindow W s)
        rw [P209.points_sideWindow hV t] at h'
        rw [P209.points_sideWindow hW s]; exact h h'
    rcases nested hS o₁ o₂ oR hl r₁ r₂ ⟨_, hz₁, hz₂⟩ with h | h
    · exact two_sweeps f₁.2 f₂.2 (hle v₁ v₂ h) (hcon o₂ s₂) (drawn_miss hJ o₁ o₂ hl h) p₁ p₂ hO hy hyi hf.2
    · exact two_sweeps f₂.2 f₁.2 (hle v₂ v₁ h) (hcon o₁ s₁) (drawn_miss hJ o₂ o₁ (Ne.symm hl) h) p₂ p₁ hO.symm
        (frontier_germ hO hy hyi) hyi hf.1

/-- The central slot r holds a wall of the central kind. -/
def Rooted (J : AuxiliaryField) (r : ℕ) : Prop := ∃ R, comparisonWalls J r = some R ∧ WallParity false R

theorem exists_frontier (hJ : P231.Fair J) {d : DepthReader} {r n : ℕ} {s : Side} {a : List ℕ} {W : Wall} (h : CallerAt d J r n s a W) :
    ∃ y, y ∈ frontier (points (callerFrom d J r n s a).node.domain) := by
  have hW := P231.occurs_of hJ h.wall h.parity
  have hp := h.present
  rw [P231.caller_node h.wall] at hp ⊢
  have h1 := P231.node_nonempty hJ hW s hp
  obtain ⟨-, -, -, y, hy, -⟩ := P223.outside_of_dirichlet (P220.sideWindow_dirichlet (valid_of (hJ.good.valid false) hW) (hJ.good.ok W hW).1 s)
  have hle : points (P231.swp J W s a).domain ⊆ points (sideWindow W s) :=
    from_domain_le (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a
  rw [← Set.Nonempty, nonempty_frontier_iff]
  exact ⟨h1, fun h2 => hy (hle (h2 ▸ mem_univ y))⟩

theorem caller_eq (hJ : P231.Fair J) {d : DepthReader} {r n₁ n₂ : ℕ} {s₁ s₂ : Side} {a₁ a₂ : List ℕ} {W₁ W₂ : Wall} (hR : Rooted J r)
    (h₁ : CallerAt d J r n₁ s₁ a₁ W₁) (h₂ : CallerAt d J r n₂ s₂ a₂ W₂)
    (hD : (callerFrom d J r n₁ s₁ a₁).node.domain = (callerFrom d J r n₂ s₂ a₂).node.domain)
    (hk : (callerFrom d J r n₁ s₁ a₁).kind = (callerFrom d J r n₂ s₂ a₂).kind) : callerFrom d J r n₁ s₁ a₁ = callerFrom d J r n₂ s₂ a₂ := by
  obtain ⟨R, hR, hRp⟩ := hR
  obtain ⟨y, hy⟩ := exists_frontier hJ h₁
  obtain ⟨i, hi, -⟩ := P201.exists_bl isOpen_univ (mem_univ y)
  obtain ⟨rfl, rfl, rfl⟩ := address_inj hJ.good hR hRp h₁ h₂ (i := i) (y := y) (by rw [hD]) hy hi (P231.kind_eq hk).1
  rfl

section
variable {d : DepthReader} {b : ComparisonBase} {s : ℕ}

/-- Every canonical caller is the caller of a present slot. -/
theorem slot_of (hJ : P231.Fair (b.scalar s)) (hR : Rooted (b.scalar s) (b.roots s)) {C : UnroutedCaller}
    (hC : CanonicalCaller d (b.scalar s) (b.roots s) C) : ∃ m, Present d b s m ∧ slotCaller d b s m = C := by
  obtain ⟨n, t, a, W, h1, h2, h3, rfl, h4⟩ := hC
  obtain ⟨k, k1, k2⟩ := P231.exists_slot (b := b) ⟨h1, h2, h3, h4⟩
  obtain ⟨n', t', a', W', h5, e⟩ := P231.slot_at k1
  refine ⟨k, k1, ?_⟩
  rw [e] at k2 ⊢
  exact (caller_eq hJ hR ⟨h1, h2, h3, h4⟩ h5 k2.1 k2.2.2.1).symm

/-- One slot for domain, kind and side. -/
theorem slot_unique (hJ : P231.Fair (b.scalar s)) (hR : Rooted (b.scalar s) (b.roots s)) {n m : ℕ} (hn : Present d b s n) (hm : Present d b s m)
    (hD : (slotCaller d b s n).node.domain = (slotCaller d b s m).node.domain) (hk : (slotCaller d b s n).kind = (slotCaller d b s m).kind) : n = m := by
  obtain ⟨n₁, t₁, a₁, W₁, h1, e1⟩ := P231.slot_at hn
  obtain ⟨n₂, t₂, a₂, W₂, h2, e2⟩ := P231.slot_at hm
  have e : slotCaller d b s n = slotCaller d b s m := by
    rw [e1, e2] at hD hk ⊢; exact caller_eq hJ hR h1 h2 hD hk
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩) (hm.2 n h hn.1)
  · exact h
  · exact absurd (by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩) (hn.2 m h hm.1)

/-- **Few large callers near a bounded window.** -/
theorem large_finite (hd : IsGraphDepth d) (hG : Good (b.scalar s)) (hJ : P231.Fair (b.scalar s)) (hR : Rooted (b.scalar s) (b.roots s))
    {V : Set ℂ} (hV : Bornology.IsBounded V) {ε : ℝ≥0∞} (hε : 0 < ε) :
    {n | Present d b s n ∧ (points (slotCaller d b s n).node.domain ∩ V).Nonempty ∧ ε ≤ Metric.ediam (points (slotCaller d b s n).node.domain)}.Finite := by
  set S := comparisonWalls (b.scalar s) with hS
  set ρ := b.roots s with hρ
  obtain ⟨R, hR1, hR2⟩ := id hR
  have hocc : (comparisonWalls (b.scalar s) (b.roots s)).isSome := by rw [hR1]; rfl
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (4 * r) < ε := by
    obtain ⟨δ, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have h1' : (0 : ℝ) < δ := by exact_mod_cast h1
    refine ⟨δ / 4, by positivity, ?_⟩
    rw [show 4 * ((δ : ℝ) / 4) = δ by ring, ENNReal.ofReal_coe_nnreal]; exact h2
  obtain ⟨t, -, ht⟩ := hV.isCompact_closure.elim_nhds_subcover (fun x => ball x r) fun x _ => ball_mem_nhds x hr0
  let D : ℕ → Set ℂ := fun n => (pt ⁻¹' P221.fullWallBall S ρ n)ᶜ
  choose N hN using fun z : ℂ => hG.mesh d hd ρ hocc z r (2 * r) (by linarith)
  choose δ hδ hlow using fun z : ℂ => P221.spherical_buffer_diameter (pt '' closedBall z r) (pt '' ball z (2 * r))
    ((isCompact_closedBall z r).image OnePoint.continuous_coe) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    (image_mono (closedBall_subset_ball (by linarith)))
  let F : Set (Set ℂ) := ⋃ z ∈ t, ⋃ n ∈ Finset.range (N z), connectedComponentIn (D n) '' {x ∈ D n | δ z ≤ sDiam (closure (pt '' connectedComponentIn (D n) x))}
  have hF : F.Finite := t.finite_toSet.biUnion fun z _ => (Finset.range (N z)).finite_toSet.biUnion fun n _ => hG.null ρ R hR1 hR2 n (δ z) (hδ z)
  have hfin : (F ×ˢ (univ : Set (Fin 3))).Finite := hF.prod finite_univ
  refine Set.Finite.of_finite_image (f := fun n => (points (slotCaller d b s n).node.domain, (slotCaller d b s n).kind)) (hfin.subset ?_) ?_
  · rintro _ ⟨n, ⟨hn, ⟨x, hx, hxV⟩, hbig⟩, rfl⟩
    refine ⟨?_, mem_univ _⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (subset_closure hxV))
    have hcomp := (P221.plan_caller_readout hG.geo hG.read hG.ball hd hocc hn.1).1.component
    obtain ⟨y, hy, he⟩ := hcomp
    have he' : points (slotCaller d b s n).node.domain = connectedComponentIn (D (slotCaller d b s n).depth) x := by
      rw [he] at hx ⊢; exact (connectedComponentIn_eq hx)
    have hxD : x ∈ D (slotCaller d b s n).depth := connectedComponentIn_subset _ _ (he' ▸ hx)
    have hout : ¬ closure (connectedComponentIn (D (slotCaller d b s n).depth) x) ⊆ ball z (2 * r) := fun h => by
      rw [← he'] at h
      have h2 : Metric.ediam (points (slotCaller d b s n).node.domain) ≤ ENNReal.ofReal (4 * r) := by
        refine (Metric.ediam_mono (subset_closure.trans h)).trans (Metric.ediam_le fun u hu v hv => ?_)
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (by have := dist_triangle_right u v z; rw [mem_ball] at hu hv; linarith)
      exact absurd (hbig.trans h2) (not_le.2 hr)
    refine mem_iUnion₂.2 ⟨z, hz, mem_iUnion₂.2 ⟨(slotCaller d b s n).depth, ?_, x, ⟨hxD, hlow z _ ?_ ?_⟩, he'.symm⟩⟩
    · by_contra hc
      exact hout (hN z _ (not_lt.1 fun h => hc (Finset.mem_range.2 h)) x ⟨hxD, ball_subset_closedBall hxz⟩)
    · exact ⟨pt x, subset_closure ⟨x, mem_connectedComponentIn hxD, rfl⟩, x, ball_subset_closedBall hxz, rfl⟩
    · intro hsub
      refine hout fun v hv => ?_
      obtain ⟨w, hw, e⟩ := hsub (image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, hv, rfl⟩)
      exact P202.pt_inj e ▸ hw
  · rintro n ⟨hn, -⟩ m ⟨hm, -⟩ e
    exact slot_unique hJ hR hn hm (TopologicalSpace.Opens.ext (congrArg Prod.fst e)) (congrArg Prod.snd e)

end

end CriticalFK.P1896
#print axioms CriticalFK.P1896.large_finite
#print axioms CriticalFK.P1896.slot_of
