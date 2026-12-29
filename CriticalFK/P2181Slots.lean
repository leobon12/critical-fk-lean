import CriticalFK.P2181Full

/-! P2181: a label stands once in the interface of a slice (`slice_one`); the interfaces which passages and terminals consume are sorted (`eaten_sorted`); almost every sample is a good environment (`envs`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2181
open I01 S08 P799 P965 P1645 P1647 P1648 P1514 P865 P872

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

theorem arc_one {B : List ℕ} (hB : B.Nodup) {f : ℕ → ℕ} {u w : ℕ} {S : List (ℕ × ℕ)} (hS : S = (arc B f u w).zipIdx) (h1 : ∀ r, u ≤ r → r < w → f r < B.length)
    (h2 : ∀ r r', u ≤ r → r < w → u ≤ r' → r' < w → f r = f r' → r = r') : One S := by
  intro v b b' hb hb'
  rw [mem_zip hS] at hb hb'
  unfold arc at hb hb'
  obtain ⟨k1, k2⟩ := get_range.1 hb
  obtain ⟨k3, k4⟩ := get_range.1 hb'
  have l1 := h1 (u + b) (by omega) (by omega)
  have l2 := h1 (u + b') (by omega) (by omega)
  rw [List.getElem?_eq_getElem l1, Option.getD_some] at k2
  rw [List.getElem?_eq_getElem l2, Option.getD_some] at k4
  have := h2 _ _ (by omega) (by omega) (by omega) (by omega) ((List.Nodup.getElem_inj_iff hB).1 (k2.trans k4.symm))
  omega

theorem back_inj {N u w : ℕ} (hw : w ≤ N) (r r' : ℕ) (_ : u ≤ r) (h1 : r < w) (_ : u ≤ r') (h2 : r' < w) (h : (N - r) % N = (N - r') % N) : r = r' := by
  rcases Nat.eq_zero_or_pos r with rfl | k <;> rcases Nat.eq_zero_or_pos r' with rfl | k'
  · rfl
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- **A label stands once in a slice.** -/
theorem slice_one (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hc : P1681.Cuts r) {k : ℕ} (hk : k < 2) :
    ∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) := by
  have hv := E.set.legal.at hi
  rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩
  · filter_upwards [central_ev E hi, hv, palm_blue E.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
    obtain ⟨k1, k2, k3, k4, -⟩ := central_read hi hv hp
    interval_cases k
    · refine arc_one (P656.boundary_nodup _ (disk_inj h1 h3)) (by rw [h2]; exact k3) (fun r _ h => ?_) fun r r' _ _ _ _ h => h
      rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact h.trans_le k2
    · have hN := (inner_mono (centralPanel (p.finite j ω)) k2).trans hb.2.2.le
      refine arc_one (P656.boundary_nodup _ (disk_inj h4 h6)) (by rw [h5]; exact k4) (fun r _ h => ?_) (back_inj hN)
      rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
      exact Nat.mod_lt _ (by omega)
  · have hr : isRing (.chunk n ε a b) = true := rfl
    filter_upwards [hv, ring_state E hi hr] with j hv ⟨c, z, e, s, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩
    obtain ⟨z', e', s', runs', g1, -, g3, g5, g6, -, g4, -⟩ := face_read hi hr hv
    cases k3.1.symm.trans g1.1; cases k3.2.symm.trans g1.2; cases k7.symm.trans g3
    interval_cases k
    · have hw : e.after.Valid := valid_state k1 k2 k5
      obtain ⟨f1, f2, -, -, f5, f6⟩ := outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4
      intro v d d' hd hd'
      obtain ⟨q, hq⟩ := List.getElem?_of_mem (f6 v (List.mem_map.2 ⟨_, hd, rfl⟩)).1
      have h1 := (f5 q d).1 ⟨q, v, d, rfl, rfl, hq, hd⟩
      have h2 := (f5 q d').1 ⟨q, v, d', rfl, rfl, hq, hd'⟩
      omega
    · have top : innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := (P1646.face_places _ _ _ z e s runs k3.1 k3.2 k7).2.1
      have q2 := inner_mono (facePanel (p.finite j ω).2.1 z e) g6
      rw [top] at q2
      have hin : e.child.boundary.length = runs.sum ∧ e.child.boundary.Nodup :=
        ⟨by rw [P656.boundary_length, ((step_lengths k3.1 k3.2).2 s runs k7).1], P656.boundary_nodup _ (P656.event_child_injective k4)⟩
      have hw : (if s = .left then innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊
          else runs.sum - innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊) ≤ runs.sum := by
        split_ifs
        · exact q2
        · exact Nat.sub_le _ _
      refine arc_one hin.2 g4 (fun r _ h => ?_) (back_inj hw)
      rw [hin.1]; exact Nat.mod_lt _ (by omega)

/-- **What passages and terminals consume is sorted.** -/
theorem eaten_sorted {x : PalmSample} {P : ℝ} {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isJump = false) (k : ℕ) :
    (chartInterface x P h m (i, false, k)).Pairwise fun a b => a.2 < b.2 := by
  have get : ∀ {L : List (List (ℕ × ℕ))}, (∀ l ∈ L, l.Pairwise fun a b => a.2 < b.2) → ((L[k]?).getD []).Pairwise fun a b => a.2 < b.2 := fun {L} hL => by
    cases hk : L[k]? with
    | none => exact List.Pairwise.nil
    | some l => exact hL l (List.mem_of_getElem? hk)
  have zip : ∀ L : List ℕ, L.zipIdx.Pairwise fun a b => a.2 < b.2 := fun L => by simpa using zip_sorted L fun _ => true
  rw [port_read hi, ite_eq_right Bool.false_ne_true]
  refine get ?_
  cases r with
  | fresh a => simp [MosaicPiece.inputs, readMosaicPiece]
  | central a b => simp [MosaicPiece.inputs, readMosaicPiece]
  | sweep a t u =>
    unfold MosaicPiece.inputs
    simp only [request_eq]
    split
    · intro l hl
      simp only [PeelState.freshSides, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact zip_sorted _ _
    · simp
  | terminal a t =>
    unfold MosaicPiece.inputs
    simp only [request_eq]
    split
    · split_ifs
      · intro l hl; rw [List.mem_singleton.1 hl]; exact zip _
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact zip _
    · simp
  | _ => cases hr

/-- Almost every sample and choice of marks is a good environment. -/
theorem envs (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → Env p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → Env p z.1 h z.2) ?_
  refine ae_all_iff.2 fun h => ?_
  filter_upwards [setting_ae hT hF (P1681.Gap8_of hT hF (P1648.tame_false hT hF)) hp hm h, P1648.tops_fixed hT hF Ω p hp hm h] with z h1 h2 ha
  exact ⟨h1 ha, ha, fun n t u s => h2 ha n t u s⟩

end CriticalFK.P2181
