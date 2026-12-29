import CriticalFK.P2147Loose
import CriticalFK.P2147Repair

/-! P2147: the block of a good nice chart is a family of parts of the input which fits and lies in W. `block` is the statement at one good sample, `Gap13R_of` the repaired text `P2147.Gap13`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit IsExploration jointInput)

theorem reads_mem {v : SurfaceInput} {h : ℕ} {m : MosaicMarks} {J : List ℕ} {π : List Part} (H : ReadsAll v h m J π) :
    (∀ P ∈ π, ∃ j ∈ J, Reads v (mosaicRequests h) m j P) ∧ ∀ j ∈ J, ∃ P ∈ π, Reads v (mosaicRequests h) m j P := by
  unfold ReadsAll at H
  induction H with
  | nil => simp
  | cons h1 _ ih =>
    refine ⟨fun P hP => ?_,fun j hj => ?_⟩
    · rcases List.mem_cons.1 hP with rfl | hP
      · exact ⟨_,List.mem_cons_self,h1⟩
      · obtain ⟨j,hj,h⟩ := ih.1 P hP; exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨_,List.mem_cons_self,h1⟩
      · obtain ⟨P,hP,h⟩ := ih.2 j hj; exact ⟨P,List.mem_cons_of_mem _ hP,h⟩

theorem reads_pairwise {v : SurfaceInput} {h : ℕ} {m : MosaicMarks} {J : List ℕ} {π : List Part} (H : ReadsAll v h m J π) (hJ : J.Pairwise (· ≠ ·)) (hp : ∀ P ∈ π, Proper v P)
    {R : Part → Part → Prop} (hR : ∀ i j P Q, i ≠ j → Proper v P → Reads v (mosaicRequests h) m i P → Proper v Q → Reads v (mosaicRequests h) m j Q → R P Q) : π.Pairwise R := by
  unfold ReadsAll at H
  induction H with
  | nil => exact .nil
  | @cons i P J π h1 h2 ih =>
    obtain ⟨k1,k2⟩ := List.pairwise_cons.1 hJ
    refine List.pairwise_cons.2 ⟨fun Q hQ => ?_,ih k2 fun P hP => hp P (List.mem_cons_of_mem _ hP)⟩
    obtain ⟨j,hj,h⟩ := (reads_mem h2).1 Q hQ
    exact hR i j P Q (k1 j hj) (hp P List.mem_cons_self) h1 (hp Q (List.mem_cons_of_mem _ hQ)) h

/-- **The block at one good sample.** -/
theorem block {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {e : LocalChartType} (C : Ctx y ω D V u e.1) (w : S10.WallSample)
    {K : Set ℂ} {W : Window} {J : List ℕ} (hg : Good .marks y K (points W) e (ω,u)) (hT : Tidy e.1 J) (hJ : ∀ i ∈ J, i < (mosaicRequests e.1.key.requests).length) (ha : Airy y e.1.key.requests J (ω,u)) :
    ∃ π, ReadsAll (surfaceInput y ω) e.1.key.requests u J π ∧ Fits ((surfaceInput y ω,w),D) π ∧ Within W ((surfaceInput y ω,w),D) π := by
  obtain ⟨π,h1,h2⟩ := C.parts hJ
  obtain ⟨r1,r2⟩ := reads_mem h1
  have hr : ∀ P ∈ π, ∃ j ∈ J, Reads (surfaceInput y ω) (mosaicRequests e.1.key.requests) u j P ∧ Proper (surfaceInput y ω) P := fun P hP => by
    obtain ⟨j,hj,h⟩ := r1 P hP; exact ⟨j,hj,h,h2 P hP⟩
  have hl : ∀ j ∈ J, ∃ P ∈ π, Reads (surfaceInput y ω) (mosaicRequests e.1.key.requests) u j P ∧ Proper (surfaceInput y ω) P := fun j hj => by
    obtain ⟨P,hP,h⟩ := r2 j hj; exact ⟨P,hP,h,h2 P hP⟩
  obtain ⟨-,hb,hgr,hline⟩ := hT
  refine ⟨π,h1,⟨h2,?_,?_,?_,?_⟩,?_⟩
  · exact reads_pairwise h1 (hline.imp fun h => h.1) h2 fun i j P Q hij p1 p2 q1 q2 => C.apart hij p1 p2 q1 q2
  · intro P hP Q hQ k x φ k' x' φ' k1 k2
    obtain ⟨j,-,p1,p2⟩ := hr P hP
    obtain ⟨j',-,q1,q2⟩ := hr Q hQ
    exact C.marks p2 p1 q2 q1 k1 k2
  · obtain ⟨i,q,g1,g2,g3⟩ := hg.2.1
    refine C.room hr g1 ?_ (g2 J (by rw [hgr]; exact List.mem_singleton_self _))
    cases q with
    | sweep _ _ _ => trivial
    | terminal _ _ => trivial
    | _ => rcases g3 with g3 | g3
           · cases g3
           · unfold retainedTerminal at g3; rw [g1] at g3; cases g3
  · intro b hb φ ψ k0 k1 k2 k3 k4 k5
    exact C.loose w hr hl ha hb k0 k1 k2 k3 k4 k5
  · intro P hP
    obtain ⟨j,hj,p1,p2⟩ := hr P hP
    refine C.within w p2 p1 (P2071.pieces_inside C.real hg.2.2 (b := e.2) ?_)
    have h0 : e.2.val = 0 := by have := e.2.isLt; omega
    rw [h0,hgr]; exact hj

/-- **The repaired text `P2147.Gap13`.** -/
theorem Gap13R_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2147.Gap13 := by
  intro Ω _ _ y hy q hq K W _ _
  have H : P1860.CutInputs := ⟨h53,h53',h57,mixed,dense,clock⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨A,B,a1,b1,g⟩ := P2151.good_pairs H h1 h3 hy hq hF
  have a2 := Measure.ae_ae_of_ae_prod (P2071.typical_ae h1 h3 hT h9 hy)
  have b2 := P2148.fine_joint H hT hC h9 h6 hs h1 h3 hy hq
  refine ⟨{ω | ω ∈ A ∧ ∀ᵐ u ∂mosaicMarkLaw, P2071.Typical y (ω,u)},{r | r ∈ B ∧ ∃ V, P2148.Fine (P2148.tt r) V},a1.and a2,b1.and b2,?_⟩
  rintro ω ⟨w1,w2⟩ r ⟨s1,V,s2⟩ hi
  obtain ⟨-,f1,f2,f3,-⟩ := g ω w1 r s1 hi
  obtain ⟨⟨v,w⟩,D⟩ := r
  obtain rfl : surfaceInput y ω = v := hi
  filter_upwards [w2,P1867.fair_ae] with u t1 t2 e J hg hTi hJ ha
  obtain ⟨bound,hst⟩ := hg.1.2.1
  have hR : P1824.Real y e.1 (ω,u) := Eventually.mono hst fun j hj => hj.2
  exact block ⟨f1,f2,f3,s2,t1,hR,t2,hTi.1.form⟩ w hg hTi hJ ha

end CriticalFK.P2147
#print axioms CriticalFK.P2147.Gap13R_of

theorem CriticalFK.P2147.Gap13_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1548.Gap13 :=
  CriticalFK.P2147.Gap13R_of hT hC h9 h6 hs h1 h3 h53 h53' h57 mixed dense clock

#print axioms CriticalFK.P2147.Gap13_of
