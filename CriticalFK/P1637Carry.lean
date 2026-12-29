import CriticalFK.P1637Weld
import CriticalFK.P539Volume

/-! P1637: an extraction whose placements and limit cells are moved by a homeomorphism which depends on the sample. The method
is that of `P1639Carry`, here with the images of the cells in place of readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- p moved by H. -/
def shifted (p : PrimaryData Ω) (H : Ω → ST1.Sphere ≃ₜ ST1.Sphere) : PrimaryData Ω where
  law := p.law
  scale := p.scale
  finite := p.finite
  limit ω := { p.limit ω with cell := fun a => H ω '' (p.limit ω).cell a }
  placement ω j := (p.placement ω j).trans (H ω)

variable {p : PrimaryData Ω} {H : Ω → ST1.Sphere ≃ₜ ST1.Sphere} {ω : Ω}

theorem small_image (h : ST1.Sphere ≃ₜ ST1.Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Set ST1.Sphere, Small δ S → Small ε (h '' S) := by
  obtain ⟨δ,hδ,hm⟩ := P539.modulus h hε
  refine ⟨δ,hδ,fun S hS => ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact hm _ _ (hS x hx y hy)

theorem placed_image (j : ℕ) (S : Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val)) :
    (shifted p H).placement ω j '' S = H ω '' (p.placement ω j '' S) := by
  rw [image_image]; rfl

theorem small_shift {ε δ : ℝ} (h : ∀ S : Set ST1.Sphere, Small δ S → Small ε (H ω '' S)) {j : ℕ}
    {S : Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val)}
    (hS : Small δ (p.placement ω j '' S)) : Small ε ((shifted p H).placement ω j '' S) := by
  rw [placed_image]; exact h _ hS

theorem cell_shift (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (shifted p H) ω j a = H ω '' finitePrimaryCell p ω j a := by
  simp only [finitePrimaryCell, shifted]
  cases finiteCaller (p.finite j ω) a with
  | none => simp
  | some c => exact placed_image j _

theorem option_image {A B : Type*} (o : Option A) (h : B → B) (f : A → Set B) :
    (o.map fun a => h '' f a).getD ∅ = h '' (o.map f).getD ∅ := by
  cases o <;> simp

theorem retained_shift (j h : ℕ) (m : MosaicMarks) (i : ℕ) :
    retainedCell (shifted p H) j ω h m i = H ω '' retainedCell p j ω h m i := by
  unfold retainedCell
  rw [← option_image]
  have e : (fun a : MosaicPiece (p.finite j ω) => (shifted p H).placement ω j '' a.cell) =
      fun a => H ω '' (p.placement ω j '' a.cell) := funext fun a => placed_image j _
  exact congrArg (fun f => (Option.map f (mosaicPieceAt (p.finite j ω) (p.scale j) h m i)).getD ∅) e

theorem cauchy_shift (h : PrimaryObservationCauchy p) : PrimaryObservationCauchy (shifted p H) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q] with ω h1
  filter_upwards [h1] with m h2 hadm i hi ε hε
  obtain ⟨δ,hδ,hm⟩ := P539.modulus (H ω) hε
  obtain ⟨N,hN⟩ := h2 hadm i hi δ hδ
  refine ⟨N,fun j hj k hk => ?_⟩
  obtain ⟨h3,h4⟩ := hN j hj k hk
  change (∀ z ∈ retainedCell (shifted p H) j ω q m i, ∃ w ∈ retainedCell (shifted p H) k ω q m i,
      dist z w < ε) ∧ ∀ w ∈ retainedCell (shifted p H) k ω q m i,
        ∃ z ∈ retainedCell (shifted p H) j ω q m i, dist z w < ε
  rw [retained_shift, retained_shift]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hd⟩ := h3 x hx
    exact ⟨_,mem_image_of_mem _ hy,hm _ _ hd⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hd⟩ := h4 x hx
    exact ⟨_,mem_image_of_mem _ hy,hm _ _ hd⟩

theorem exploration_shift (h : ExplorationMesh p) : ExplorationMesh (shifted p H) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω ⟨h1,h2,h3,h4,h5⟩
  refine ⟨fun a ε hε => ?_,fun a ε hε v hv => ?_,fun ε hε => ?_,h4,h5⟩
  · obtain ⟨δ,hδ,hm⟩ := small_image (H ω) hε
    obtain ⟨s,hs,h6⟩ := h1 a δ hδ
    exact ⟨s,hs,h6.mono fun j hj l r k1 k2 => small_shift hm (hj l r k1 k2)⟩
  · obtain ⟨δ,hδ,hm⟩ := small_image (H ω) hε
    obtain ⟨h0,t,ht,ht',h6⟩ := h2 a δ hδ v hv
    exact ⟨h0,t,ht,ht',h6.mono fun j hj l z k1 k2 => small_shift hm (hj l z k1 k2)⟩
  · obtain ⟨δ,hδ,hm⟩ := small_image (H ω) hε
    obtain ⟨⟨s,hs,h6⟩,h7⟩ := h3 δ hδ
    refine ⟨⟨s,hs,h6.mono fun j hj lo hi k1 => small_shift hm (hj lo hi k1)⟩,fun a => ?_⟩
    obtain ⟨s,hs,h8⟩ := h7 a
    exact ⟨s,hs,h8.mono fun j hj l z e k1 k2 lo hi k3 => small_shift hm (hj l z e k1 k2 lo hi k3)⟩

theorem cells_shift (h : PrimaryCellComparison p) : PrimaryCellComparison (shifted p H) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω ⟨h1,h2⟩
  refine ⟨fun a ε hε => ?_,fun ε hε => ?_⟩
  · obtain ⟨δ,hδ,hm⟩ := P539.modulus (H ω) hε
    filter_upwards [h1 a δ hδ] with j hj
    rw [cell_shift]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hd⟩ := hj z hz
    exact ⟨_,mem_image_of_mem _ hw,hm _ _ hd⟩
  · obtain ⟨δ,hδ,hm⟩ := P539.modulus (H ω) hε
    filter_upwards [h2 δ hδ] with j hj t u v
    exact hm _ _ (hj t u v)

theorem mesh_shift (h : S12.L7_2_mesh_exact (primaryExperiment p)) :
    S12.L7_2_mesh_exact (primaryExperiment (shifted p H)) := by
  change ∀ᵐ ω ∂p.law, _
  have h' : ∀ᵐ ω ∂p.law, S12.UniformCellMeshExact ((primaryExperiment p).cell ω) ((primaryExperiment p).remaining ω) := h
  filter_upwards [h'] with ω h1 ε hε
  obtain ⟨δ,hδ,hm⟩ := small_image (H ω) hε
  obtain ⟨A,hA⟩ := h1 δ hδ
  exact ⟨A,fun a ha => hm _ (hA a ha)⟩

theorem fill_shift (h : PrimaryCellsFill p) : PrimaryCellsFill (shifted p H) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω h1 U hU hne
  obtain ⟨a,h2,h3,h4⟩ := h1 (H ω ⁻¹' U) (hU.preimage (H ω).continuous) (hne.preimage (H ω).surjective)
  refine ⟨a,h2,?_,h4⟩
  change closure (H ω '' (p.limit ω).cell a) ⊆ U
  rw [← (H ω).image_closure]
  exact image_subset_iff.2 h3

theorem joint_shift (h : S12.L7_2_joint_repaired (primaryExperiment p)) :
    S12.L7_2_joint_repaired (primaryExperiment (shifted p H)) := by
  obtain ⟨⟨a, b, c, d, e⟩, f, g, i, k⟩ := h
  have hr : ∀ n, (primaryExperiment (shifted p H)).finiteRead n = (primaryExperiment p).finiteRead n := fun n => by
    funext ω q
    simp only [primaryExperiment, primaryFiniteRead, shifted]
    cases finiteCaller (p.finite n ω) ((Encodable.decode (Nat.unpair q).1).getD []) <;> rfl
  refine ⟨⟨a, b, c, d, fun n φ hφ hb => ?_⟩, fun n => ?_, g, i, k⟩
  · simp only [hr]; exact e n φ hφ hb
  · rw [hr]; exact f n

theorem primary_shift (h : IsPrimaryExtraction p) : IsPrimaryExtraction (shifted p H) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨h1,h2,h3,h4,mesh_shift h5,joint_shift h6,cells_shift h7,h8,exploration_shift h9,fill_shift h10,h11,cauchy_shift h12⟩

/-- Placed data stay placed, for the moved welds. -/
theorem placed_shift {Ω₀ Z : Type} [MeasurableSpace Ω₀] [MeasurableSpace Z] {T : S48.TreeSpace Ω₀} {Φ : S48.FanSpace T Z}
    {R : P661.Raw Z Ω} (h : P661.Placed Φ R ω) (h1 : ST1.Sphere ≃ₜ ST1.Sphere) {R' : P661.Raw Z Ω}
    (hs : R'.scale = R.scale) (hx : R'.x = R.x) (hq : R'.q = R.q) (he : ∀ side w, R'.e ω side w = h1 (R.e ω side w))
    (hH : ∀ j, HEq (R'.H ω j) ((R.H ω j).trans h1)) (hview : ∀ side a, MapsTo (Φ.view ((R.q ω).2.2 side) a)
      (Metric.closedBall 0 1) (Metric.closedBall 0 1)) : P661.Placed Φ R' ω := by
  obtain ⟨l, s, x, q, e, H⟩ := R
  obtain ⟨l', s', x', q', e', H'⟩ := R'
  dsimp only at hs hx hq he hview
  subst hs hx hq
  have hH' : ∀ j, H' ω j = (H ω j).trans h1 := fun j => eq_of_heq (hH j)
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨a1, fun ε hε => ?_, fun ε hε side a => ?_⟩
  · obtain ⟨δ,hδ,hm⟩ := P539.modulus h1 hε
    filter_upwards [a2 δ hδ] with j hj t u v
    change dist (H' ω j _) (H' ω j _) < ε
    rw [hH']; exact hm _ _ (hj t u v)
  · obtain ⟨δ,hδ,hm⟩ := P539.modulus h1 hε
    filter_upwards [a3 (min δ ε) (lt_min hδ hε) side a, a3 ε hε side a] with j ⟨c, hc, hj⟩ ⟨c', hc', hj'⟩
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    refine ⟨c, hc, ?_⟩
    obtain ⟨b1, b2, -, b4⟩ := hj'
    refine ⟨b1, b2, fun u hu => ?_, b4⟩
    obtain ⟨w, hw, hd⟩ := hj.2.2.1 u hu
    refine ⟨w, hw, ?_⟩
    have hv := hview side a hw
    change dist (H' ω j u) (S08.closureExtension (e' ω side) _) < ε
    rw [hH', ext_apply _ hv, he]
    have := hm _ _ (hd.trans_le (min_le_left _ _))
    rwa [ext_apply _ hv] at this

end CriticalFK.P1637
#print axioms CriticalFK.P1637.primary_shift
#print axioms CriticalFK.P1637.placed_shift
