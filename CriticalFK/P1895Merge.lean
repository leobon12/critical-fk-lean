import CriticalFK.P1895Match
import CriticalFK.P1895Trace

/-! P1895: two copies (field J, signed field J'), with the same J and the same directions of the loops of J' in a connected window U. The crossing loops of the
two copies have the same traces in U. If on each of finitely many connected pieces the two copies have the same bit "J' and J have the same direction", then
the two signed fields differ on the smaller window by a constant in (π/2)ℤ. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166
open IGBlueprint.Lib.N2_3 (oSet kSet oWin isOpen_oSet oSet_subset_kSet isCompact_kSet)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {J K J' K' : AuxiliaryField} {U : Window} {s : Finset ℕ}

theorem inside_symm {S T : WallSystem} (h : InsideSame U S T) : InsideSame U T S := fun L hL => (h L hL).symm

/-- A crossing loop of the first field through w has a partner of the second field, with the same jump near w up to a constant. -/
theorem partner (hε : Scales ε) (hJ : Fine ε J) (hK : Fine ε K) (hin : InsideSame U (walls false J) (walls false K)) (he : localField U J = localField U K)
    {w : ℂ} (hw : w ∈ points U) {L : ST3.Loop} (hL : L ∈ crossing (walls false J) U {w}) :
    ∃ M ∈ crossing (walls false K) U {w}, ∃ V : Set ℂ, IsOpen V ∧ w ∈ V ∧ ∃ c : ℝ, ∀ᵐ z, z ∈ V → jump (walls false J) L z - jump (walls false K) M z = c := by
  obtain ⟨s, hs, hws, hsU⟩ := exists_small U.isOpen hw
  let F := (crossing_fin hJ hsU).toFinset
  let G := (crossing_fin hK hsU).toFinset
  have hF : (F : Set ST3.Loop) = crossing (walls false J) U (oSet s) := Set.Finite.coe_toFinset _
  have hG : (G : Set ST3.Loop) = crossing (walls false K) U (oSet s) := Set.Finite.coe_toFinset _
  have eF : ∀ M, M ∈ F ↔ M ∈ crossing (walls false J) U (oSet s) := fun M => by rw [← hF]; rfl
  have eG : ∀ M, M ∈ G ↔ M ∈ crossing (walls false K) U (oSet s) := fun M => by rw [← hG]; rfl
  obtain ⟨c, hc⟩ := flat hε hJ hK hin he hs ⟨w, hws⟩ hsU F G hF hG
  obtain ⟨V, hV, hwV, hVs, a, ha⟩ := near_step (walls false J) F (isOpen_oSet s) hws
  obtain ⟨V', hV', hwV', -, b, hb⟩ := near_step (walls false K) G (isOpen_oSet s) hws
  have hLw : pt w ∈ L.trace := by obtain ⟨x, hx, z, hz, rfl⟩ := hL.2.2; rw [mem_singleton_iff.1 hz] at hx; exact hx
  have hLF : L ∈ F := (eF L).2 (crossing_mono (singleton_subset_iff.2 hws) hL)
  have h1 := fun z => sum_through hJ.valid (fun M => jump (walls false J) M z) (F := F) (fun M hM => ((eF M).1 hM).1) hLF hLw
  by_cases hex : ∃ M ∈ G, pt w ∈ M.trace
  · obtain ⟨M, hM, hMw⟩ := hex
    have hMc := (eG M).1 hM
    have h2 := fun z => sum_through hK.valid (fun M => jump (walls false K) M z) (F := G) (fun M hM => ((eG M).1 hM).1) hM hMw
    refine ⟨M, ⟨hMc.1, hMc.2.1, pt w, hMw, mem_image_of_mem _ rfl⟩, V ∩ V', hV.inter hV', ⟨hwV, hwV'⟩, c - a + b, ?_⟩
    filter_upwards [hc] with z hz hzV
    have h3 := hz (hVs hzV.1)
    rw [ha z hzV.1, hb z hzV.2, h1, h2] at h3
    linarith
  · exfalso
    obtain ⟨W, hW, rfl⟩ := hL.1
    refine jump_jumps hJ.valid hW (hJ.pole W hW) (hV.inter hV') ⟨hwV, hwV'⟩ hLw (c - a + b) ?_
    filter_upwards [hc] with z hz hzV
    have h3 := hz (hVs hzV.1)
    have h4 : G.filter (fun M => pt w ∈ M.trace) = ∅ := Finset.filter_eq_empty_iff.2 fun M hM h => hex ⟨M, hM, h⟩
    rw [ha z hzV.1, hb z hzV.2, h1, h4, Finset.sum_empty] at h3
    linarith

/-- The second field has the loops of the first one. -/
def Paired (J J' : AuxiliaryField) : Prop := ∀ L : ST3.Loop, (∃ W, Occurs (walls false J) W ∧ W.loop = L) ↔ ∃ W, Occurs (walls false J') W ∧ W.loop = L

theorem crossing_paired (h : Paired J J') (C : Set ℂ) : crossing (walls false J') U C = crossing (walls false J) U C := by
  ext L; unfold crossing; simp only [mem_ofPred_eq, h L]

/-- On one loop the two jumps are equal or opposite. -/
theorem jump_sign (hJ : ValidSystem false (walls false J)) (hJ' : ValidSystem false (walls false J')) (h : Paired J J') {L : ST3.Loop}
    (hL : ∃ W, Occurs (walls false J) W ∧ W.loop = L) (hn : jump (walls false J') L ≠ jump (walls false J) L) (z : ℂ) :
    jump (walls false J') L z = - jump (walls false J) L z := by
  obtain ⟨W', hW', e⟩ := (h L).1 hL
  obtain ⟨W, hW, rfl⟩ := hL
  have e1 : ∀ z, jump (walls false J') W.loop z = if pt z ∈ awayRegion W.loop poleLoop then Real.pi * leftSign W' else 0 := fun z => by
    have := jump_eq hJ' hW' z; rwa [e] at this
  have h1 : leftSign W' ≠ leftSign W := fun h2 => hn (funext fun z => by rw [e1, jump_eq hJ hW, h2])
  have h2 : leftSign W' = - leftSign W := by
    unfold leftSign at h1 ⊢
    split_ifs at h1 ⊢ <;> simp_all
  rw [e1, jump_eq hJ hW, h2]
  split_ifs <;> ring

/-- The bit of a piece. -/
def bit (U : Window) (D : Set ℂ) (J J' : AuxiliaryField) (P : Set Sph) : Prop :=
  ∃ L ∈ crossing (walls false J) U D, P ⊆ L.trace ∧ jump (walls false J') L = jump (walls false J) L

/-- What two copies have in common. -/
structure Alike (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (U : Window) (J J' K K' : AuxiliaryField) : Prop where
  fineJ : Fine ε J
  fineJ' : Fine ε J'
  fineK : Fine ε K
  fineK' : Fine ε K'
  pairJ : Paired J J'
  pairK : Paired K K'
  field : localField U J = localField U K
  inside : InsideSame U (walls false J) (walls false K)
  inside' : InsideSame U (walls false J') (walls false K')

/-- Crossing loops of the two copies have the same points in U. -/
theorem same_points (hε : Scales ε) (h : Alike ε U J J' K K') {D : Set ℂ} (hDU : D ⊆ points U) {x : Sph} (hx : x ∈ pt '' D)
    (hL : ∃ L ∈ crossing (walls false J) U D, x ∈ L.trace) : ∃ M ∈ crossing (walls false K) U D, x ∈ M.trace := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨L, hL, hxL⟩ := hL
  obtain ⟨M, hM, -⟩ := partner hε h.fineJ h.fineK h.inside h.field (hDU hw) (L := L) ⟨hL.1, hL.2.1, _, hxL, mem_image_of_mem _ rfl⟩
  refine ⟨M, crossing_mono (singleton_subset_iff.2 hw) hM, ?_⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := hM.2.2
  rw [mem_singleton_iff.1 hz] at hx; exact hx

/-- **Same bits, same signed field up to a constant.** -/
theorem merge (hε : Scales ε) (h : Alike ε U J J' K K') (hs : IsPreconnected (oSet s)) (hne : (oSet s).Nonempty) {D : Set ℂ} (hsD : kSet s ⊆ D)
    (hD : IsCompact D) (hDU : D ⊆ points U) {P : Set (Set Sph)}
    (hP : ∀ Q ∈ P, IsPreconnected Q ∧ Q ⊆ pt '' D ∧ (∀ x ∈ Q, ∃ L ∈ crossing (walls false J) U D, x ∈ L.trace) ∧ ∀ x ∈ Q, ∃ L ∈ crossing (walls false K) U D, x ∈ L.trace)
    (hcov : ∀ L ∈ crossing (walls false J) U (kSet s), L.trace ∩ pt '' kSet s ⊆ ⋃₀ P)
    (hb : ∀ Q ∈ P, bit U D J J' Q ↔ bit U D K K' Q) :
    ∃ j : ℤ, ∀ φ : Test (oWin s), restrictField (oWin s) J'.rep φ - restrictField (oWin s) K'.rep φ = j * (Real.pi / 2) * mass φ := by
  have hsU : kSet s ⊆ points U := hsD.trans hDU
  let F := (crossing_fin h.fineJ hsU).toFinset
  let G := (crossing_fin h.fineK hsU).toFinset
  have hF : (F : Set ST3.Loop) = crossing (walls false J) U (oSet s) := Set.Finite.coe_toFinset _
  have hG : (G : Set ST3.Loop) = crossing (walls false K) U (oSet s) := Set.Finite.coe_toFinset _
  have eF : ∀ M, M ∈ F ↔ M ∈ crossing (walls false J) U (oSet s) := fun M => by rw [← hF]; rfl
  have eG : ∀ M, M ∈ G ↔ M ∈ crossing (walls false K) U (oSet s) := fun M => by rw [← hG]; rfl
  have hloc : ∀ w ∈ oSet s, ∃ V, IsOpen V ∧ w ∈ V ∧ ∃ c, ∀ᵐ z, z ∈ V → step F (walls false J') z - step G (walls false K') z = c := by
    intro w hw
    have hwU := hsU (oSet_subset_kSet s hw)
    obtain ⟨V, hV, hwV, -, a, ha⟩ := near_step (walls false J') F (isOpen_oSet s) hw
    obtain ⟨V', hV', hwV', -, b, hb'⟩ := near_step (walls false K') G (isOpen_oSet s) hw
    have thr : ∀ {R : WallSystem} {M : ST3.Loop}, M ∈ crossing R U {w} → pt w ∈ M.trace := fun {R M} hM => by
      obtain ⟨x, hx, z, hz, rfl⟩ := hM.2.2; rw [mem_singleton_iff.1 hz] at hx; exact hx
    by_cases hex : ∃ L ∈ F, pt w ∈ L.trace
    · obtain ⟨L, hL, hLw⟩ := hex
      have hLc := (eF L).1 hL
      obtain ⟨M, hM, V₂, hV₂, hwV₂, c, hc⟩ := partner hε h.fineJ h.fineK h.inside h.field hwU (L := L) ⟨hLc.1, hLc.2.1, _, hLw, mem_image_of_mem _ rfl⟩
      have hMw := thr hM
      have hMG : M ∈ G := (eG M).2 (crossing_mono (singleton_subset_iff.2 hw) hM)
      have h1 := fun z => sum_through h.fineJ.valid (fun M => jump (walls false J') M z) (F := F) (fun M hM => ((eF M).1 hM).1) hL hLw
      have h2 := fun z => sum_through h.fineK.valid (fun M => jump (walls false K') M z) (F := G) (fun M hM => ((eG M).1 hM).1) hMG hMw
      obtain ⟨Q, hQ, hwQ⟩ := hcov L (crossing_mono (oSet_subset_kSet s) hLc) ⟨hLw, mem_image_of_mem _ (oSet_subset_kSet s hw)⟩
      obtain ⟨q1, -, q3, q4⟩ := hP Q hQ
      obtain ⟨L', hL', hL'w, hQL⟩ := one_loop h.fineJ.valid hD hDU q1 q3 hwQ
      obtain rfl := loop_unique h.fineJ.valid hL'.1 hLc.1 hL'w hLw
      obtain ⟨M', hM', hM'w, hQM⟩ := one_loop h.fineK.valid hD hDU q1 q4 hwQ
      obtain rfl := loop_unique h.fineK.valid hM'.1 hM.1 hM'w hMw
      have b1 : bit U D J J' Q ↔ jump (walls false J') L' = jump (walls false J) L' := by
        refine ⟨?_, fun e => ⟨L', hL', hQL, e⟩⟩
        rintro ⟨N, hN, hQN, e⟩
        rwa [loop_unique h.fineJ.valid hN.1 hL'.1 (hQN hwQ) hLw] at e
      have b2 : bit U D K K' Q ↔ jump (walls false K') M' = jump (walls false K) M' := by
        refine ⟨?_, fun e => ⟨M', hM', hQM, e⟩⟩
        rintro ⟨N, hN, hQN, e⟩
        rwa [loop_unique h.fineK.valid hN.1 hM'.1 (hQN hwQ) hMw] at e
      have hbb := (b1.symm.trans (hb Q hQ)).trans b2
      by_cases e1 : jump (walls false J') L' = jump (walls false J) L'
      · have e2 := hbb.1 e1
        refine ⟨(V ∩ V') ∩ V₂, (hV.inter hV').inter hV₂, ⟨⟨hwV, hwV'⟩, hwV₂⟩, a - b + c, ?_⟩
        filter_upwards [hc] with z hz hzV
        have h3 := hz hzV.2
        rw [ha z hzV.1.1, hb' z hzV.1.2, h1, h2, e1, e2]; linarith
      · have e2 := fun e => e1 (hbb.2 e)
        refine ⟨(V ∩ V') ∩ V₂, (hV.inter hV').inter hV₂, ⟨⟨hwV, hwV'⟩, hwV₂⟩, a - b - c, ?_⟩
        filter_upwards [hc] with z hz hzV
        have h3 := hz hzV.2
        rw [ha z hzV.1.1, hb' z hzV.1.2, h1, h2, jump_sign h.fineJ.valid h.fineJ'.valid h.pairJ hL'.1 e1 z, jump_sign h.fineK.valid h.fineK'.valid h.pairK hM'.1 e2 z]
        linarith
    · have hex2 : ¬ ∃ M ∈ G, pt w ∈ M.trace := by
        rintro ⟨M, hM, hMw⟩
        have hMc := (eG M).1 hM
        obtain ⟨L, hL, -⟩ := partner hε h.fineK h.fineJ (inside_symm h.inside) h.field.symm hwU (L := M) ⟨hMc.1, hMc.2.1, _, hMw, mem_image_of_mem _ rfl⟩
        exact hex ⟨L, (eF L).2 (crossing_mono (singleton_subset_iff.2 hw) hL), thr hL⟩
      refine ⟨V ∩ V', hV.inter hV', ⟨hwV, hwV'⟩, a - b, ae_of_all _ fun z hz => ?_⟩
      have h4 : F.filter (fun M => pt w ∈ M.trace) = ∅ := Finset.filter_eq_empty_iff.2 fun M hM h => hex ⟨M, hM, h⟩
      have h5 : G.filter (fun M => pt w ∈ M.trace) = ∅ := Finset.filter_eq_empty_iff.2 fun M hM h => hex2 ⟨M, hM, h⟩
      rw [ha z hz.1, hb' z hz.2, h4, h5, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  obtain ⟨c, hc⟩ := const_of_local (isOpen_oSet s) hs hloc
  -- the constant is a multiple of π
  have hstep : ∀ (F : Finset ST3.Loop) (S : WallSystem) (z : ℂ), ∃ j : ℤ, step F S z = Real.pi * j := fun F S z => by
    choose j hj using fun L => jump_pi S L z
    exact ⟨∑ L ∈ F, j L, by rw [step, Finset.sum_congr rfl fun L _ => hj L, ← Finset.mul_sum]; push_cast; rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, c = Real.pi * m := by
    obtain ⟨z, -, hz⟩ := ae_pick (isOpen_oSet s) hne hc
    obtain ⟨a, ha⟩ := hstep F (walls false J') z
    obtain ⟨b, hb⟩ := hstep G (walls false K') z
    exact ⟨a - b, by rw [← hz, ha, hb]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := fam_flat (E := oWin s) (restrictField (oWin s) J'.rep - restrictField (oWin s) K'.rep) fun i => by
    have h1 := star hε h.fineJ' h.fineK' h.inside' hs hne hsU F G (by rw [crossing_paired h.pairJ, hF]) (by rw [crossing_paired h.pairK, hG]) i
    obtain ⟨k, hk⟩ := up_mass hne i
    have h2 : (restrictField (oWin s) J'.rep - restrictField (oWin s) K'.rep) (fam (oWin s) i) = J'.rep (up s i) - K'.rep (up s i) := by
      change restrictField (oWin s) J'.rep (fam (oWin s) i) - restrictField (oWin s) K'.rep (fam (oWin s) i) = _
      rw [Lib.N4_7.restrictField_apply le_top, Lib.N4_7.restrictField_apply le_top]; rfl
    rw [h2, ← h1]
    refine cis_turns (AddSubgroup.mem_zmultiples_iff.2 ⟨2 * m * k, ?_⟩)
    have h3 : ∫ z, (step F (walls false J') z - step G (walls false K') z) * fam (oWin s) i z = ∫ z, Real.pi * m * fam (oWin s) i z := by
      refine integral_congr_ae ?_
      filter_upwards [hc] with z hz
      by_cases hzs : z ∈ oSet s
      · rw [hz hzs]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hzs ((fam (oWin s) i).tsupport_subset h), mul_zero, mul_zero]
    rw [mass, up_coe] at hk
    rw [h3, integral_const_mul, hk, zsmul_eq_mul]; push_cast; ring
  exact ⟨j, hj⟩

end CriticalFK.P1895
