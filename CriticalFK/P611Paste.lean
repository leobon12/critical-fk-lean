import CriticalFK.P611Split
import CriticalFK.P611Defs

/-! P611, part 5: **one cut** (`E2_paste`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH IsCut inSurface lenM)
open scoped ENNReal Classical
open CriticalFK.S49 (flat LoopsBy SplitLoops Clear Decor SameDecor RealMates)
open CriticalFK.ST3 (LoopCollection Occurrence occurrenceLoop)

namespace CriticalFK.P611
open CriticalFK.P439

variable {x y : Weld}

theorem real_ne (s : Side) {r : ℝ} (_ : 0 < r) : realPt (s.sign * r) ∉ half := S12E2.real_not_half _

/-- The lists of the pieces, when the numbers of the two lists agree. `a` are the dilations. -/
theorem lists_of {d e : Side → CutData} (hx : Weldable2 x) (hy : Weldable2 y) (hd : S41.IsCut 2 x.raw d) (he : S41.IsCut 2 y.raw e)
    {S : Set (Side × ℕ)} (hSd : ∀ q, q ∈ S ↔ ((d q.1).out q.2).isSome) (hSe : ∀ q, q ∈ S ↔ ((e q.1).out q.2).isSome)
    (hlab : ∀ t j, lab (d t).out j = lab (e t).out j) {a : Side × ℕ → ℝ} (ha : ∀ q, 0 < a q)
    (htot : ∀ q ∈ S, ∀ u, bank 2 (fieldOf x (dil (a q) ((d q.1).piece q.2))) u (Ioi 0) = bank 2 (fieldOf y ((e q.1).piece q.2)) u (Ioi 0)) (t : Side) :
    Lists x y t {j | (t, j) ∈ S} (fun j => dil (a (t, j)) ((d t).piece j)) fun j => (e t).piece j := by
  have zd : ∀ {x : Weld} {d : Side → CutData}, S41.IsCut 2 x.raw d → ∀ j, ((d t).out j).isSome → (d t).idx j = 0 := fun hd j hj => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hj
    exact ((list_info (hd t)).1 _ _ _ hg).1
  exact
    { left := fun j hj => piece_dil (ha _) (piece_of hd ((hSd (t, j)).1 hj))
      right := fun j hj => piece_of he ((hSe (t, j)).1 hj)
      tot := fun j hj u => htot (t, j) hj u
      allL := fun p' hp' => by
        obtain ⟨m, hm, hU⟩ := (list_info (hd t)).2 p' hp'
        exact ⟨m, (hSd (t, m)).2 hm, hU⟩
      allR := fun q' hq' => by
        obtain ⟨m, hm, hU⟩ := (list_info (he t)).2 q' hq'
        exact ⟨m, (hSe (t, m)).2 hm, hU⟩
      injL := fun j hj j' hj' hU => by
        have h1 := (hSd (t, j)).1 hj
        have h2 := (hSd (t, j')).1 hj'
        exact (hd t).2.1 j j' h1 h2 ((zd hd j h1).trans (zd hd j' h2).symm) hU
      injR := fun j hj j' hj' hU => by
        have h1 := (hSe (t, j)).1 hj
        have h2 := (hSe (t, j')).1 hj'
        exact (he t).2.1 j j' h1 h2 ((zd he j h1).trans (zd he j' h2).symm) hU
      ord := fun j hj j' hj' => by
        show ((d t).piece j).a t.opp < ((d t).piece j').a t.opp ↔ _
        rw [← list_ord hx (hd t) j j' ((hSd (t, j)).1 hj) ((hSd (t, j')).1 hj'), ← list_ord hy (he t) j j' ((hSe (t, j)).1 hj) ((hSe (t, j')).1 hj'),
          hlab t j, hlab t j'] }

/-- The limit of `φ` at a point, on the sphere. -/
theorem lim_cap {K : Set ℂ} (hK : IsClosed K) {φ : ℂ → ℂ} {ξ ξ' : ℂ} (h : Tendsto φ (𝓝[closedH \ K] ξ) (𝓝 ξ')) :
    Tendsto (atInfinity φ) (𝓝[closure half \ hole K] (pt ξ)) (𝓝 (pt ξ')) := by
  have h2 : pt ⁻¹' (closure half \ hole K) = closedH \ K := by
    ext u
    show pt u ∈ closure half ∧ pt u ∉ hole K ↔ _
    rw [pt_closed, mem_hole hK]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩
  have hE := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
  have h1 : 𝓝[closure half \ hole K] (pt ξ) = map pt (𝓝[closedH \ K] ξ) := by
    rw [show map pt (𝓝[closedH \ K] ξ) = 𝓝[pt '' (closedH \ K)] (pt ξ) from hE.map_nhdsWithin_eq _ _, ← h2, image_preimage_eq_inter_range]
    exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (OnePoint.isOpen_range_coe.mem_nhds ⟨ξ, rfl⟩))).symm
  rw [h1, tendsto_map'_iff]
  exact (OnePoint.continuous_coe.tendsto _).comp h

/-- And back. -/
theorem lim_plane {F : SphereMap} {ψ : ℂ → ℂ} {A : Set Sph} {z z' : ℂ} (h : Tendsto F (𝓝[A] (pt z)) (𝓝 (pt z')))
    (e : ∀ u ∈ pt ⁻¹' A, pt (ψ u) = F (pt u)) : Tendsto ψ (𝓝[pt ⁻¹' A] z) (𝓝 z') := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
  have h1 : Tendsto (pt : ℂ → Sph) (𝓝[pt ⁻¹' A] z) (𝓝[A] (pt z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  refine (h.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using (e u hu).symm

theorem dil_trace {a : ℝ} (d : Piece) (A : Set Sph) : (dil a d).F '' A = d.F '' (dilation a '' A) := by
  rw [← image_comp]; rfl

/-- **One cut**, for configurations. -/
theorem paste {Γ Γ' : LoopCollection} {d e : Side → CutData} {Δ Δ' : Side → ℕ → LoopCollection} (hd : S41.IsCut 2 x.raw d) (he : S41.IsCut 2 y.raw e)
    (hx : Weldable2 x) (hy : Weldable2 y) (rx : x.ray = lenM 2 x.h) (ry : y.ray = lenM 2 y.h) (hr : PairRem H x.c.finiteTrace y.c.finiteTrace)
    (Sx : SplitLoops Γ d Δ) (Sy : SplitLoops Γ' e Δ') (q₀ : Side × ℕ) (h₀ : ((d q₀.1).out q₀.2).isSome)
    (hc : ∀ t j, (((d t).out j).isSome ↔ ((e t).out j).isSome) ∧ lab (d t).out j = lab (e t).out j ∧
      ((t, j) ≠ q₀ → ((d t).out j).isSome → SameDecor (fieldAt (d t).out j, Δ t j) (fieldAt (e t).out j, Δ' t j)))
    {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ} (hξ : ξ ∈ closedH) (hξ' : ξ' ∈ closedH)
    (M : DMatch (fieldAt (d q₀.1).out q₀.2, Δ q₀.1 q₀.2) (fieldAt (e q₀.1).out q₀.2, Δ' q₀.1 q₀.2) K K' ξ ξ' φ)
    (Cx : Clear Γ (inSurface ((d q₀.1).piece q₀.2) K)) (Cy : Clear Γ' (inSurface ((e q₀.1).piece q₀.2) K')) :
    ∃ ψ, DMatch (x.h, Γ) (y.h, Γ') (inSurface ((d q₀.1).piece q₀.2) K) (inSurface ((e q₀.1).piece q₀.2) K')
      (localCoord ((d q₀.1).piece q₀.2).F ξ) (localCoord ((e q₀.1).piece q₀.2).F ξ') ψ := by
  let S : Set (Side × ℕ) := {q | ((d q.1).out q.2).isSome}
  have hSd : ∀ q, q ∈ S ↔ ((d q.1).out q.2).isSome := fun q => Iff.rfl
  have hSe : ∀ q, q ∈ S ↔ ((e q.1).out q.2).isSome := fun q => (hc q.1 q.2).1
  have ha : ∀ q : Side × ℕ, ∃ a : ℝ, 0 < a ∧ (q = q₀ → a = 1) ∧ (q ≠ q₀ → q ∈ S → fieldAt (e q.1).out q.2 = chg 2 hWin (mulChart a) (fieldAt (d q.1).out q.2) ∧
      LoopsBy (dilation a) univ univ (Δ q.1 q.2) (Δ' q.1 q.2)) := fun q => by
    by_cases h : q ∈ S ∧ q ≠ q₀
    · obtain ⟨a, h1, h2, h3⟩ := (hc q.1 q.2).2.2 h.2 h.1
      exact ⟨a, h1, fun h' => absurd h' h.2, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨1, one_pos, fun _ => rfl, fun h1 h2 => absurd ⟨h2, h1⟩ h⟩
  choose a ha0 ha1 ha2 using ha
  -- the fields of the pieces
  have fd : ∀ q ∈ S, fieldAt (d q.1).out q.2 = fieldOf x ((d q.1).piece q.2) := fun q hq => fieldAt_eq (hd q.1) hq
  have fe : ∀ q ∈ S, fieldAt (e q.1).out q.2 = fieldOf y ((e q.1).piece q.2) := fun q hq => fieldAt_eq (he q.1) ((hSe q).1 hq)
  have hP₀ : dil (a q₀) ((d q₀.1).piece q₀.2) = (d q₀.1).piece q₀.2 := by rw [ha1 q₀ rfl, dil_one]
  have hf : ∀ q ∈ S, q ≠ q₀ → fieldOf x (dil (a q) ((d q.1).piece q.2)) = fieldOf y ((e q.1).piece q.2) := fun q hq hn => by
    rw [← fe q hq, (ha2 q hn hq).1, fd q hq]
    exact field_dil (ha0 q) (piece_of hd hq) x.h
  have Ms := M.surf
  change OutsideMatch (fieldAt (d q₀.1).out q₀.2) (fieldAt (e q₀.1).out q₀.2) K K' φ at Ms
  rw [fd q₀ h₀, fe q₀ h₀] at Ms
  have hL := lists_of hx hy hd he hSd hSe (fun t j => (hc t j).2.1) ha0 fun q hq u => by
    by_cases h : q = q₀
    · subst h
      rw [hP₀, bank_Ioi, bank_Ioi]; exact Ms.total u
    · rw [hf q hq h]
  let i₀ : Σ t : Side, {j | (t, j) ∈ S} := ⟨q₀.1, q₀.2, h₀⟩
  have hi : ∀ i : Σ t : Side, {j | (t, j) ∈ S}, i ≠ i₀ → (i.1, i.2.1) ≠ q₀ := fun i hi h => hi (by
    obtain ⟨t, j, hj⟩ := i
    obtain rfl : (t, j) = q₀ := h
    rfl)
  have hf' : ∀ i : Σ t : Side, {j | (t, j) ∈ S}, i ≠ i₀ → fieldOf x (dil (a (i.1, i.2.1)) ((d i.1).piece i.2)) = fieldOf y ((e i.1).piece i.2) :=
    fun i h => hf (i.1, i.2.1) i.2.2 (hi i h)
  have M' : OutsideMatch (fieldOf x (dil (a (i₀.1, i₀.2.1)) ((d i₀.1).piece i₀.2))) (fieldOf y ((e i₀.1).piece i₀.2)) K K' φ := by
    show OutsideMatch (fieldOf x (dil (a q₀) ((d q₀.1).piece q₀.2))) _ K K' φ
    rw [hP₀]; exact Ms
  have hl : ∀ s, ∃ J P Q, Lists x y s J P Q := fun s => ⟨_, _, _, hL s⟩
  have p₀ := piece_of hd h₀
  have p₀' := piece_of he ((hSe q₀).1 h₀)
  have f := fine_piece hx p₀
  have f' := fine_piece hy p₀'
  have O := outside hx hy rx ry hr hL i₀ hf' M'
  have W := way hx hy hL i₀ hf' M' (φ' := back K φ) fun z hz => back_left Ms hz
  have W' := way hy hx (fun t => (hL t).symm) i₀ (fun i h => (hf' i h).symm) (symm M' (by show Fine (fieldOf x (dil (a q₀) ((d q₀.1).piece q₀.2))); rw [hP₀]; exact f) f')
    (φ' := φ) fun z hz => (back_mem Ms hz).2
  set Ψ : SphereMap := psi x (glue x y) (fun i : Σ t : Side, {j | (t, j) ∈ S} => dil (a (i.1, i.2.1)) ((d i.1).piece i.2))
    (fun i => (e i.1).piece i.2) (mapAt i₀ φ) with hΨ
  set ψ : ℂ → ℂ := psiC x (glue x y) (fun i : Σ t : Side, {j | (t, j) ∈ S} => dil (a (i.1, i.2.1)) ((d i.1).piece i.2))
    (fun i => (e i.1).piece i.2) (mapAt i₀ φ) with hψ
  have hO : inSurface (dil (a (i₀.1, i₀.2.1)) ((d i₀.1).piece i₀.2)) K = inSurface ((d q₀.1).piece q₀.2) K := congrArg (fun p => inSurface p K) hP₀
  rw [hO] at O
  -- the pasted map in the plane and on the sphere
  have offx : offHole ((d q₀.1).piece q₀.2) (hole K) = closedH \ inSurface ((d q₀.1).piece q₀.2) K := by
    obtain ⟨_, _, c⟩ := S12E2.piece_chart p₀; exact off_eq c K
  have offy : offHole ((e q₀.1).piece q₀.2) (hole K') = closedH \ inSurface ((e q₀.1).piece q₀.2) K' := by
    obtain ⟨_, _, c⟩ := S12E2.piece_chart p₀'; exact off_eq c K'
  have hpt : ∀ z ∈ closedH \ inSurface ((d q₀.1).piece q₀.2) K, pt (ψ z) = Ψ (pt z) := fun z hz => by
    refine W.psiC_pt W' ?_
    show z ∈ offHole (dil (a q₀) ((d q₀.1).piece q₀.2)) (holeAt i₀ K i₀)
    rw [hP₀, holeAt_self, offx]; exact hz
  have htop : Ψ pole = pole := W.psi_top
  -- in the pieces
  have hhole : ∀ w ∈ closure half, w ∉ hole K → Ψ (((d q₀.1).piece q₀.2).F w) = ((e q₀.1).piece q₀.2).F (atInfinity φ w) := fun w hw hn => by
    have h1 := W.psi_piece i₀ hw (by rw [holeAt_self]; exact hn)
    rw [mapAt_self] at h1
    rw [← hP₀]; exact h1
  have hrest : ∀ q ∈ S, q ≠ q₀ → ∀ w ∈ closure half, Ψ ((dil (a q) ((d q.1).piece q.2)).F w) = ((e q.1).piece q.2).F w := fun q hq hn w hw => by
    have h2 : (⟨q.1, q.2, hq⟩ : Σ t : Side, {j | (t, j) ∈ S}) ≠ i₀ := fun h => hn (by
      have h3 := congrArg (fun i : Σ t : Side, {j | (t, j) ∈ S} => (i.1, i.2.1)) h
      exact h3)
    have h1 := W.psi_piece ⟨q.1, q.2, hq⟩ hw (by rw [holeAt_ne h2]; exact notMem_empty _)
    rw [mapAt_ne h2] at h1; exact h1
  refine ⟨ψ, O, ?_, ⟨Cx, Cy⟩, ?_⟩
  · -- the loops
    obtain ⟨E, hE⟩ := off_equiv hx hd Sx hSd h₀ Ms.closed.1 M.clear.1 Cx
    obtain ⟨E', hE'⟩ := off_equiv hy he Sy hSe h₀ Ms.closed.2 M.clear.2 Cy
    have key : ∀ q : S, ∃ k : {δ : Occurrence (Δ q.1.1 q.1.2) // q.1 = q₀ → flat (occurrenceLoop δ).trace ⊆ closedH \ K} ≃
        {δ : Occurrence (Δ' q.1.1 q.1.2) // q.1 = q₀ → flat (occurrenceLoop δ).trace ⊆ closedH \ K'},
        ∀ δ, (q.1 = q₀ → flat (occurrenceLoop (k δ).1).trace = φ '' flat (occurrenceLoop δ.1).trace) ∧
          (q.1 ≠ q₀ → (occurrenceLoop δ.1).trace = dilation (a q.1) '' (occurrenceLoop (k δ).1).trace) := by
      rintro ⟨q, hq⟩
      by_cases h : q = q₀
      · subst h
        obtain ⟨k, hk⟩ := M.loops
        refine ⟨(Equiv.subtypeEquivRight fun δ => by simp).trans (k.trans (Equiv.subtypeEquivRight fun δ => by simp)), fun δ => ⟨fun _ => hk _, fun h => absurd rfl h⟩⟩
      · obtain ⟨b, hb⟩ := (ha2 q h hq).2
        let b' : Occurrence (Δ q.1 q.2) ≃ Occurrence (Δ' q.1 q.2) := (Equiv.subtypeUnivEquiv fun i => subset_univ _).symm.trans b.symm
        refine ⟨(Equiv.subtypeUnivEquiv fun δ h' => absurd h' h).trans (b'.trans (Equiv.subtypeUnivEquiv fun δ h' => absurd h' h).symm),
          fun δ => ⟨fun h' => absurd h' h, fun _ => ?_⟩⟩
        have h1 := (hb (b.symm ⟨δ.1, subset_univ _⟩)).2.2
        rw [b.apply_symm_apply] at h1; exact h1
    choose k hk using key
    refine ⟨E.symm.trans ((Equiv.sigmaCongrRight k).trans E'), fun i => ?_⟩
    obtain ⟨p, rfl⟩ := E.surjective i
    show flat (occurrenceLoop (E' (Equiv.sigmaCongrRight k (E.symm (E p)))).1).trace = _
    rw [E.symm_apply_apply]
    obtain ⟨q, δ⟩ := p
    have hA := (E ⟨q, δ⟩).2
    have hA' := (E' ⟨q, k q δ⟩).2
    obtain ⟨t1, t2, t3⟩ := hE ⟨q, δ⟩
    obtain ⟨t1', t2', t3'⟩ := hE' ⟨q, k q δ⟩
    show flat (occurrenceLoop (E' ⟨q, k q δ⟩).1).trace = _
    refine flat_image (F := Ψ) (fun z hz => hpt z (hA hz)) (fun z hz => ?_) fun z' hz' => ?_
    · have hz1 : pt z ∈ (occurrenceLoop (E ⟨q, δ⟩).1).trace := hz
      rw [t1] at hz1
      rw [t1']
      by_cases h : q.1 = q₀
      · obtain ⟨q, hq⟩ := q
        obtain rfl : q = q₀ := h
        obtain ⟨w, hw, e1⟩ := hz1
        have hn : w ∉ hole K := fun h' => (hA hz).2 (by rw [surface_eq p₀]; exact ⟨w, h', e1⟩)
        rw [← e1, hhole w (t2 hw) hn]
        refine mem_image_of_mem _ ?_
        have e2 := (hk _ δ).1 rfl
        induction w using OnePoint.rec with
        | infty => exact (pole_transfer t3 t3' (δ.2 rfl) Ms.cont ((k _ δ).2 rfl) Ms.inv.choose_spec.1 Ms.inv.choose_spec.2 e2).1 hw
        | coe u =>
          have : φ u ∈ flat (occurrenceLoop (k _ δ).1).trace := e2 ▸ mem_image_of_mem φ hw
          exact this
      · have e2 := (hk _ δ).2 h
        change pt z ∈ _ '' (occurrenceLoop δ.1).trace at hz1
        rw [e2, ← dil_trace] at hz1
        obtain ⟨w, hw, e1⟩ := hz1
        rw [← e1, hrest q.1 q.2 h w (t2' hw)]
        exact mem_image_of_mem _ hw
    · have hz1 : pt z' ∈ (occurrenceLoop (E' ⟨q, k q δ⟩).1).trace := hz'
      rw [t1'] at hz1
      have fin : ∀ {u : Sph}, Ψ u = pt z' → u ≠ pole := fun {u} h h' => by
        rw [h', htop] at h; exact OnePoint.coe_ne_infty z' h.symm
      obtain ⟨w', hw', e1⟩ := hz1
      by_cases h : q.1 = q₀
      · obtain ⟨q, hq⟩ := q
        obtain rfl : q = q₀ := h
        have hn : w' ∉ hole K' := fun h' => (hA' hz').2 (by rw [surface_eq p₀']; exact ⟨w', h', e1⟩)
        have e2 := (hk _ δ).1 rfl
        have : ∃ w ∈ (occurrenceLoop δ.1).trace, w ∉ hole K ∧ atInfinity φ w = w' := by
          induction w' using OnePoint.rec with
          | infty => exact ⟨pole, (pole_transfer t3 t3' (δ.2 rfl) Ms.cont ((k _ δ).2 rfl) Ms.inv.choose_spec.1 Ms.inv.choose_spec.2 e2).2 hw',
              fun h' => hn ((pole_iff Ms f f').1 h'), rfl⟩
          | coe u' =>
            have h1 : u' ∈ flat (occurrenceLoop (k _ δ).1).trace := hw'
            rw [e2] at h1
            obtain ⟨u, hu, rfl⟩ := h1
            exact ⟨pt u, hu, fun h' => (δ.2 rfl hu).2 ((mem_hole Ms.closed.1).1 h').1, rfl⟩
        obtain ⟨w, hw, hwn, rfl⟩ := this
        have e3 := (hhole w (t2 hw) hwn).trans e1
        exact ⟨_, t1 ▸ mem_image_of_mem _ hw, fin e3, e3⟩
      · have e2 := (hk _ δ).2 h
        have e3 := (hrest q.1 q.2 h w' (t2' hw')).trans e1
        refine ⟨_, ?_, fin e3, e3⟩
        rw [t1]
        show _ ∈ _ '' (occurrenceLoop δ.1).trace
        rw [e2, ← dil_trace]
        exact mem_image_of_mem _ hw'
  · -- the root
    have z1 : pt (localCoord ((d q₀.1).piece q₀.2).F ξ) = ((d q₀.1).piece q₀.2).F (pt ξ) := pt_value (piece_fin hx p₀ (pt_closed.2 hξ) (OnePoint.coe_ne_infty ξ))
    have z1' : pt (localCoord ((e q₀.1).piece q₀.2).F ξ') = ((e q₀.1).piece q₀.2).F (pt ξ') :=
      pt_value (piece_fin hy p₀' (pt_closed.2 hξ') (OnePoint.coe_ne_infty ξ'))
    have hend := glue_end hx hy hl (hL q₀.1) (m := q₀.2) h₀
    have hreal : pt ξ ∉ half → pt ξ' ∉ half ∧ glue x y (((d q₀.1).piece q₀.2).F (pt ξ)) = ((e q₀.1).piece q₀.2).F (pt ξ') := fun hn => by
      rcases M.root.2 with ⟨h, -⟩ | ⟨rfl, rfl⟩ | ⟨t, r, r', hr0, hr0', rfl, rfl, eb⟩
      · exact absurd (S13C0.pt_mem.2 h) hn
      · refine ⟨hn, ?_⟩
        have h1 := hend.1
        change glue x y ((dil (a q₀) ((d q₀.1).piece q₀.2)).F (pt 0)) = _ at h1
        rwa [hP₀] at h1
      · refine ⟨real_ne t hr0', ?_⟩
        change bank 2 (fieldAt (d q₀.1).out q₀.2) t (Ioc 0 r) = bank 2 (fieldAt (e q₀.1).out q₀.2) t (Ioc 0 r') at eb
        rw [fd q₀ h₀, fe q₀ h₀, bank_point hx p₀ t hr0, bank_point hy p₀' t hr0'] at eb
        have h1 := glue_piece hx hy hl (hL q₀.1) (m := q₀.2) h₀ t hr0 hr0' (by
          show bank 2 (fieldOf x (dil (a q₀) ((d q₀.1).piece q₀.2))) t (Ioo 0 r) = _
          rw [hP₀]; exact eb)
        change glue x y ((dil (a q₀) ((d q₀.1).piece q₀.2)).F _) = _ at h1
        rwa [hP₀] at h1
    refine ⟨?_, ?_⟩
    · have h1 := lim_edge W (i₀ := i₀) (piece_inj hx ((hL q₀.1).left _ h₀)) (pt_closed.2 hξ) (pt_closed.2 hξ')
        (by rw [holeAt_self, mapAt_self]; exact lim_cap Ms.closed.1 M.root.1) (fun hn => by
          show glue x y ((dil (a q₀) ((d q₀.1).piece q₀.2)).F (pt ξ)) = _
          rw [hP₀]; exact (hreal hn).2)
      rw [holeAt_self] at h1
      change Tendsto Ψ (𝓝[closure half \ (dil (a q₀) ((d q₀.1).piece q₀.2)).F '' hole K] ((dil (a q₀) ((d q₀.1).piece q₀.2)).F (pt ξ)))
        (𝓝 (((e q₀.1).piece q₀.2).F (pt ξ'))) at h1
      rw [hP₀, ← z1, ← z1'] at h1
      have h2 : pt ⁻¹' (closure half \ ((d q₀.1).piece q₀.2).F '' hole K) = closedH \ inSurface ((d q₀.1).piece q₀.2) K := offx
      rw [← h2]
      exact lim_plane h1 fun u hu => hpt u (h2 ▸ hu)
    · by_cases hn : pt ξ ∈ half
      · have h1 : ξ' ∈ H := by
          rcases M.root.2 with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨t, r, r', hr0, -, rfl, -⟩
          · exact h
          · exact absurd hn (by have := S12E2.real_not_half 0; simpa [realPt] using this)
          · exact absurd hn (real_ne t hr0)
        refine Or.inl ⟨S13C0.pt_mem.1 ?_, S13C0.pt_mem.1 ?_⟩
        · rw [z1]; obtain ⟨_, _, c⟩ := S12E2.piece_chart p₀
          exact (S12E2.piece_sub p₀ (c.1.1.2.2.1.mapsTo hn)).1
        · rw [z1']; obtain ⟨_, _, c⟩ := S12E2.piece_chart p₀'
          exact (S12E2.piece_sub p₀' (c.1.1.2.2.1.mapsTo (S13C0.pt_mem.2 h1))).1
      · obtain ⟨hn', hg⟩ := hreal hn
        have harc := S12E2.piece_bdry p₀ (pt_closed.2 hξ) hn
        rw [← z1] at harc
        rw [← z1, ← z1'] at hg
        by_cases hh : pt (localCoord ((d q₀.1).piece q₀.2).F ξ) ∈ half
        · exact Or.inl ⟨S13C0.pt_mem.1 hh, S13C0.pt_mem.1 (hg ▸ (glue_half hx hy hl harc).2 hh)⟩
        · refine Or.inr ?_
          rcases bdry_cases (P436.arcs_sub hx harc) hh with h1 | h1 | ⟨t, r, hr0, h1⟩
          · exact absurd h1 (OnePoint.coe_ne_infty _)
          · rw [h1, glue_zero hx hy hl] at hg
            exact Or.inl ⟨OnePoint.coe_injective h1, (OnePoint.coe_injective hg).symm⟩
          · obtain ⟨r', hr0', h2, h3⟩ := real_mate hx hy hl rx ry t hr0
            rw [h1, h2] at hg
            exact Or.inr ⟨t, r, r', hr0, hr0', OnePoint.coe_injective h1, (OnePoint.coe_injective hg).symm, h3⟩

/-- **E2_paste** with the repaired clause. No hypotheses. -/
theorem E2_paste_repaired : E2_paste := by
  intro x y c c' d e Δ Δ' hd he hx hy hr Sx Sy s m hm hc K K' ξ ξ' φ hξ hξ' M Cx Cy
  exact paste (x := S41.Cut.weld (x.1, c) d) (y := S41.Cut.weld (y.1, c') e) hd he hx hy rfl rfl hr Sx Sy (s, m) hm hc hξ hξ' M Cx Cy

end CriticalFK.P611
