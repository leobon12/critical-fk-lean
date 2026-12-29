import CriticalFK.P1700Defs

/-! P1700: homeomorphisms of the two discs which carry labels to labels give a homeomorphism of the glued spheres. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1700
open S07 S48 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Glued points sit at the labels `t` and `-t`. -/
theorem cross (h0 : Φ.start = none) {q : ℝ × (Bool → Z)} (hd : ∀ side, RegularDisk (rootDisk Φ q side)) {e : Bool → S08.SphereClosureMap}
    (h : Welded Φ q e) {u v : ClosedDisk} (huv : e false u = e true v) :
    ∃ t, u.1 = (Φ.rooted (q.2 false) []).label t ∧ v.1 = (Φ.rooted (q.2 true) []).label (-t) := by
  obtain ⟨a1, a2, -, a4, a5⟩ := id h
  have hu : u.1 ∈ sphere (0 : ℂ) 1 := by
    have h1 : e false u ∈ range (e false) ∩ range (e true) := ⟨mem_range_self u, huv ▸ mem_range_self v⟩
    rw [a4] at h1
    obtain ⟨w, hw, h2⟩ := h1
    rw [ext_apply _ (sphere_subset_closedBall hw)] at h2
    rw [← a1 h2]; exact hw
  obtain ⟨t, ht⟩ := P1637.label_onto (rooted_regular h0 (hd false)) hu
  have hm : ((Φ.rooted (q.2 true) []).label (-t)) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (P660.label_norm (rooted_regular h0 (hd true)) _).le
  have h1 := a5 t
  rw [ht, ext_apply _ (sphere_subset_closedBall hu), ext_apply _ hm] at h1
  exact ⟨t, ht.symm, congrArg Subtype.val (a2 (huv.symm.trans h1))⟩

theorem glued_of {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    (h : Welded Φ q e) {u v : ClosedDisk} {t : ℝ} (hu : u.1 = (Φ.rooted (q.2 false) []).label t)
    (hv : v.1 = (Φ.rooted (q.2 true) []).label (-t)) : e false u = e true v := by
  have h1 := h.2.2.2.2 t
  rw [← hu, ← hv, ext_apply _ u.2, ext_apply _ v.2] at h1
  exact h1

section glue
variable {q q' : ℝ × (Bool → Z)} {e e' : Bool → S08.SphereClosureMap} {G : Bool → ClosedDisk ≃ₜ ClosedDisk}

theorem label_back (h0 : Φ.start = none) (hd : ∀ side, RegularDisk (rootDisk Φ q side))
    (hG : ∀ s t (w : ClosedDisk), w.1 = (Φ.rooted (q.2 s) []).label t → (G s w).1 = (Φ.rooted (q'.2 s) []).label t)
    {s : Bool} {t : ℝ} {w : ClosedDisk} (h : (G s w).1 = (Φ.rooted (q'.2 s) []).label t) : w.1 = (Φ.rooted (q.2 s) []).label t := by
  have hm : ((Φ.rooted (q.2 s) []).label t) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (P660.label_norm (rooted_regular h0 (hd s)) _).le
  have h1 := hG s t ⟨_, hm⟩ rfl
  exact congrArg Subtype.val ((G s).injective (Subtype.ext (h.trans h1.symm)))

theorem glue_homeo (h0 : Φ.start = none) (hd : ∀ side, RegularDisk (rootDisk Φ q side)) (hd' : ∀ side, RegularDisk (rootDisk Φ q' side))
    (h : Welded Φ q e) (h' : Welded Φ q' e')
    (hG : ∀ s t (w : ClosedDisk), w.1 = (Φ.rooted (q.2 s) []).label t → (G s w).1 = (Φ.rooted (q'.2 s) []).label t) :
    ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ s w, g (e s w) = e' s (G s w) := by
  have key : ∀ u v, e false u = e true v ↔ e' false (G false u) = e' true (G true v) := fun u v => by
    constructor
    · intro k
      obtain ⟨t, h1, h2⟩ := cross h0 hd h k
      exact glued_of h' (hG _ _ _ h1) (hG _ _ _ h2)
    · intro k
      obtain ⟨t, h1, h2⟩ := cross h0 hd' h' k
      exact glued_of h (label_back h0 hd hG h1) (label_back h0 hd hG h2)
  have onto : ∀ {p : ℝ × (Bool → Z)} {d : Bool → S08.SphereClosureMap}, Welded Φ p d →
      Function.Surjective (Sum.elim (d false) (d true)) := fun {p d} hd z => by
    have : z ∈ range (d false) ∪ range (d true) := hd.2.2.1 ▸ mem_univ z
    rcases this with ⟨w, hw⟩ | ⟨w, hw⟩
    exacts [⟨.inl w, hw⟩, ⟨.inr w, hw⟩]
  obtain ⟨H, hH⟩ := homeo_of_fibres (f := Sum.elim (e false) (e true)) (g := Sum.elim (e' false) (e' true) ∘ Sum.map (G false) (G true))
    ((e false).continuous.sumElim (e true).continuous)
    (((e' false).continuous.sumElim (e' true).continuous).comp ((G false).continuous.sumMap (G true).continuous)) (onto h)
    ((onto h').comp (Sum.map_surjective.2 ⟨(G false).surjective, (G true).surjective⟩))
    (by
      rintro (a | a) (b | b)
      · exact h.1.eq_iff.trans (h'.1.eq_iff.trans (G false).injective.eq_iff).symm
      · exact key a b
      · exact eq_comm.trans ((key b a).trans eq_comm)
      · exact h.2.1.eq_iff.trans (h'.2.1.eq_iff.trans (G true).injective.eq_iff).symm)
  refine ⟨H, fun s w => ?_⟩
  cases s
  exacts [hH (.inl w), hH (.inr w)]

theorem direct_trans {a b : ST1.Sphere ≃ₜ ST1.Sphere} (ha : Direct a) (hb : Direct b) : Direct (a.trans b) := hb.comp ha

theorem direct_symm {a : ST1.Sphere ≃ₜ ST1.Sphere} (ha : Direct a) : Direct a.symm := by
  have h1 := (ContinuousMap.Homotopic.refl (⟨a.symm, a.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere))).comp ha
  have e1 : (⟨a.symm, a.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp ⟨a, a.continuous⟩ = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => a.symm_apply_apply x
  rw [e1] at h1
  exact h1.symm

/-- The orientation of the glued homeomorphism, from the blue disc. -/
theorem glue_direct (hT : TurnDirect) (h0 : Φ.start = none) (hd : ∀ side, RegularDisk (rootDisk Φ q side))
    (hd' : ∀ side, RegularDisk (rootDisk Φ q' side)) (hu : Upright e) (hu' : Upright e')
    (hG : ∀ s t (w : ClosedDisk), w.1 = (Φ.rooted (q.2 s) []).label t → (G s w).1 = (Φ.rooted (q'.2 s) []).label t)
    {g : ST1.Sphere ≃ₜ ST1.Sphere} (hg : ∀ s w, g (e s w) = e' s (G s w)) : Direct g := by
  obtain ⟨h, h1, h2⟩ := hu
  obtain ⟨h', h1', h2'⟩ := hu'
  have h3 := hT _ _ (rooted_regular h0 (hd false)) (rooted_regular h0 (hd' false)) (G false) ((h.trans g).trans h'.symm) (hG false) fun w => by
    change h'.symm (g (h (OnePoint.some w.1))) = _
    rw [← h2, hg, h2', h'.symm_apply_apply]
  have h4 := direct_trans (direct_trans (direct_symm (a := h) h1) h3) (b := h') h1'
  have e1 : (h.symm.trans ((h.trans g).trans h'.symm)).trans h' = g := by
    ext x; simp
  rwa [e1] at h4

theorem glue_cells (hg' : ∀ s a, MapsTo (Φ.view (q.2 s) a) (closedBall 0 1) (closedBall 0 1))
    (hg'' : ∀ s a, MapsTo (Φ.view (q'.2 s) a) (closedBall 0 1) (closedBall 0 1))
    (hc : ∀ s a (w : ClosedDisk), w.1 ∈ Φ.view (q.2 s) a '' closedBall 0 1 ↔ (G s w).1 ∈ Φ.view (q'.2 s) a '' closedBall 0 1)
    {g : ST1.Sphere ≃ₜ ST1.Sphere} (hg : ∀ s w, g (e s w) = e' s (G s w)) (A : S12.Address) :
    g '' gluedCell Φ q e A = gluedCell Φ q' e' A := by
  unfold gluedCell
  set s := (P661.sideOf A).1
  set a := (P661.sideOf A).2
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : w ∈ closedBall (0 : ℂ) 1 := (hg' s a).image_subset hw
    rw [ext_apply _ hw', hg]
    exact ⟨_, (hc s a ⟨w, hw'⟩).1 hw, ext_apply _ (G s ⟨w, hw'⟩).2⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ closedBall (0 : ℂ) 1 := (hg'' s a).image_subset hw
    obtain ⟨u, hu⟩ := (G s).surjective ⟨w, hw'⟩
    refine ⟨_, ⟨u.1, (hc s a u).2 (by rw [hu]; exact hw), rfl⟩, ?_⟩
    rw [ext_apply _ u.2, ext_apply _ hw', hg, hu]

end glue

end CriticalFK.P1700
#print axioms CriticalFK.P1700.glue_homeo
#print axioms CriticalFK.P1700.glue_direct
#print axioms CriticalFK.P1700.glue_cells
