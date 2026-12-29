import CriticalFK.P1552Pass

/-! P1552: the assembly. Typical properties of one copy and finitely many classes for the five relations, in each of the finitely many parts of the window W
(`H24.split`), give finitely many classes of passages. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data IsExploration)

/-- **All passages in W**, from the comparison in every part of W. -/
theorem all_passages {N : ℕ} {W : Window} {P O : Fin N → Window} (hW : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)) (hP : ∀ i, P598.Inside (P i) (O i))
    (hO : ∀ i j, i ≠ j → Disjoint (closure (O i : Set ℂ)) (closure (O j : Set ℂ))) {w w' : Full} {V V' : Visits} (h : Good w V) (h' : Good w' V')
    (hR : ∀ i, Match W (P i) (O i) w V w' V') : (w.1.1,w'.1.1) ∈ Passages .marks (points W) := by
  intro a s t p hp hst ht hT
  obtain ⟨p₀,hp₀,hs⟩ := node_shows h.tour a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  have ht' := (shows_life hs t).1 ht
  have e := h.births.trunk a s t hst ht'
  have hc : IsPreconnected (P598.trunk .marks w.1.1 a s t) := by
    rw [e]
    exact isPreconnected_Icc.image _ ((h.level.cont _ ⟨a,rfl⟩ _).mono fun x hx => lt_of_le_of_lt (by exact_mod_cast hx.2) ht')
  have hne : (P598.trunk .marks w.1.1 a s t).Nonempty := by
    rw [e]; exact ⟨_,mem_image_of_mem _ ⟨le_rfl,by gcongr⟩⟩
  -- the trunk is connected, so it lies in one part
  have hA : pt '' (pt ⁻¹' P598.trunk .marks w.1.1 a s t) = P598.trunk .marks w.1.1 a s t :=
    image_preimage_eq_of_subset (hT.trans (image_subset_range _ _))
  have hpc : IsPreconnected (pt ⁻¹' P598.trunk .marks w.1.1 a s t) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (hA.symm ▸ hc)
  obtain ⟨i,hi⟩ := H24.one_part hW hP hO hpc (by rw [← hA] at hne; exact hne.of_image) fun z hz => by
    obtain ⟨y,hy,hyz⟩ := hT hz
    rwa [← OnePoint.coe_injective hyz]
  exact passage h h' (hR i) (image_mono (subset_closure.trans (hP i).2)) hp hst ht (by rw [← hA]; exact image_mono hi)

/-! ### Probability -/

theorem Classes.all {A : Type} {N : ℕ} {R : Fin N → A → A → Prop} {ω : ℕ → A} (h : ∀ i, Classes (R i) ω) : Classes (fun x y => ∀ i, R i x y) ω :=
  H24.classes_all (R := fun i s t => R i (ω s) (ω t)) h

section OnCopies
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data} {U : Window} {κ : Kernel Full Seeds}

theorem OnCopies.mono {R S : (ℕ → Full) → Prop} (h : OnCopies x q U κ R) (hS : ∀ ω, R ω → S ω) : OnCopies x q U κ S := by
  intro i a
  filter_upwards [@h i] with l hl
  exact hl.mono hS

theorem OnCopies.and {R S : (ℕ → Full) → Prop} (h : OnCopies x q U κ R) (h' : OnCopies x q U κ S) : OnCopies x q U κ fun ω => R ω ∧ S ω := by
  intro i a
  filter_upwards [@h i,@h' i] with l hl hl'
  exact hl.and hl'

theorem OnCopies.all {N : ℕ} {R : Fin N → (ℕ → Full) → Prop} (h : ∀ i, OnCopies x q U κ (R i)) : OnCopies x q U κ fun ω => ∀ i, R i ω := by
  intro i a
  filter_upwards [ae_all_iff.2 fun j => @h j i] with l hl
  exact ae_all_iff.2 hl

/-- A typical property holds for all copies. -/
theorem onCopies_typical [IsMarkovKernel q] [IsProbabilityMeasure (fieldInputLaw .marks x)] [IsMarkovKernel κ] {p : Full → Prop}
    (h : ∀ᵐ w ∂K13.jointInput x q, p w) : OnCopies x q U κ fun ω => ∀ n, p (ω n) := by
  intro i a
  exact copies_all_ae _ κ (localPool_measurable U) h

end OnCopies

/-- Almost every sample has a tour which its tree shows (`P1868.joint_ae` without tidiness). -/
theorem tour_ae (hF : I01.FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel K13.Input Data} (hq : IsExploration q (I01.inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∃ V, Tour w V := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 := hq.shown
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  exact (ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => K13.Realizes r.1 r.2) (by fun_prop) h).mono fun w hw => hw.tour

/-- Two copies which are good, and which already have the relation H in the windows W, P, O, have the relation R. -/
def Given (H R : Window → Window → Window → Full → Visits → Full → Visits → Prop) (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) :
    Prop := Good w V → Good w' V' → H W P O w V w' V' → R W P O w V w' V'

/-- **The assembly**: `K13.Gap7` with the repaired relation. -/
theorem assemble (h2 : I01.FieldInputMeasurable) (g1 : Typical Births) (g2 : Typical Coverings) (g3 : Typical Level)
    (g4 : Settled (Given (fun _ _ _ _ _ _ _ => True) fun _ => Curves)) (g5 : Settled (Given (fun _ _ _ _ _ _ _ => True) Jumps))
    (g6 : Settled (Given Jumps fun _ => Breaks)) (g7 : Settled (Given Jumps Readouts))
    (g8 : Settled (Given (fun W P O w V w' V' => Jumps W P O w V w' V' ∧ Breaks P O w V w' V') Children)) : Gap7' := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W hW i0
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨N,P,O,hWP,hPO,hOU,hOc,hd⟩ := H24.split hW
  have hPW : ∀ i, points (P i) ⊆ points W := fun i => by
    change (P i : Set ℂ) ⊆ (W : Set ℂ)
    rw [hWP]; exact subset_iUnion (fun i => (P i : Set ℂ)) i
  have hgood : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → Good w V := by
    filter_upwards [g1 Ω _ x T F L hb q hq,g2 Ω _ x T F L hb q hq,g3 Ω _ x T F L hb q hq] with w a1 a2 a3 V hV
    exact ⟨hV,a1 V hV,a2 V hV,a3 V hV⟩
  have htour : ∀ᵐ w ∂K13.jointInput x q, ∃ V, Tour w V := tour_ae h2 hb.1 hq
  refine finitelyMany_of κ (passages_trans _ _) ?_
  have c1 := onCopies_typical (κ := κ) (U := U) (htour.and hgood)
  have c4 := OnCopies.all fun i => g4 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c5 := OnCopies.all fun i => g5 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c6 := OnCopies.all fun i => g6 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c7 := OnCopies.all fun i => g7 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c8 := OnCopies.all fun i => g8 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  intro i5 a₀
  filter_upwards [c1,c4,c5,c6,c7,c8] with l l1 l4 l5 l6 l7 l8
  filter_upwards [l1,l4,l5,l6,l7,l8] with ω a1 a4 a5 a6 a7 a8
  obtain ⟨n,c,hc⟩ := (((Classes.all a4).and (Classes.all a5)).and ((Classes.all a6).and ((Classes.all a7).and (Classes.all a8))))
  refine ⟨n,c,fun s t hst => ?_⟩
  obtain ⟨⟨b4,b5⟩,b6,b7,b8⟩ := hc s t hst
  obtain ⟨⟨V,hV⟩,gV⟩ := a1 s
  obtain ⟨⟨V',hV'⟩,gV'⟩ := a1 t
  have h := gV V hV
  have h' := gV' V' hV'
  refine all_passages hWP hPO hd h h' fun i => ?_
  have d5 := b5 i V V' hV hV' h h' trivial
  have d6 := b6 i V V' hV hV' h h' d5
  exact ⟨b4 i V V' hV hV' h h' trivial,d5,d6,b7 i V V' hV hV' h h' d5,b8 i V V' hV hV' h h' ⟨d5,d6⟩⟩

end CriticalFK.P1552
#print axioms CriticalFK.P1552.assemble
