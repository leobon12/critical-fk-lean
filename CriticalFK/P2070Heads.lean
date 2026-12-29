import CriticalFK.P2070Zero

/-! P2070: the head of the next operation after a sweep, in both codes (`head_at2`), and `ZeroStep` (`zeroStep`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P1801 (prts port_shape first_end once out_shape cut_ex)
open P865 (firstAt firstAt_eq request_eq adm_of isRing Adm Occurs rings mem_rings)
open P965 (endOf)
open P1800 (labels)
open P1995 (SameTime SameRequest)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j k v v' w a a' : ℕ} {n n' : S12.Address} {r r' : MosaicRequest}

/-! ### One code -/

theorem head_term {T} (h0 : (P865.reqs c)[i]? = some (.terminal n T)) (hp : 0 < requestStep x P (P865.reqs c) m n T) {z} (hz : mosaicState x n (requestStep x P (P865.reqs c) m n T) = some z) :
    endOf (labels x P c.key.requests m (i, false, 0)) false = some z.frame.active := by
  have e := stop_ports (x := x) (P := P) (m := m) h0 0 hz
  rw [ite_eq_right (fun h => by have h2 : requestStep x P (P865.reqs c) m n T = 0 := h.1; omega)] at e
  change (List.map _ _).head? = _
  rw [e]; rfl

theorem head_sweep (hx : c.Realized x P m) {u u'} (hj : (P865.reqs c)[j]? = some (.sweep n u u')) {z} (hz : mosaicState x n (requestStep x P (P865.reqs c) m n u) = some z) :
    endOf (labels x P c.key.requests m (j, false, 0)) false = some z.frame.active := by
  have hV := (adm_of hx.1).valid j _ hj
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  have hw : mosaicState x n (requestStep x P (P865.reqs c) m n u') = some w := hw
  have hlt : requestStep x P (P865.reqs c) m n u < requestStep x P (P865.reqs c) m n u' := hV.2.2.2.2.2.1
  have hlen := P1374.state_length (by rw [hw]; rfl : (mosaicState x n (requestStep x P (P865.reqs c) m n u')).isSome)
  have H : Alive x n := P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen))
  change (List.map _ _).head? = _
  rw [P1684.sweep_get hj 0 hz hw]
  exact P1883.fresh_head fun h => IsA.gone H hlt ⟨z, hz, rfl⟩ ⟨w, hw, h⟩

theorem jump_time (hx : c.Realized x P m) (hj : (P865.reqs c)[j]? = some r) (hr : r.isJump = true) :
    requestStep x P (P865.reqs c) m r.address (.beforeJump j) = firstAt x P m (P865.reqs c) j := by
  simp [requestStep, (P865.jump_step hj hr ((adm_of hx.1).valid _ _ hj)).1]

/-! ### Both codes -/

/-- **The active slot after a sweep is the head of a consumer**, in both codes. -/
theorem head_at2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {t u t1 u1} (hi : (P865.reqs c)[i]? = some (.sweep n t u)) (hi' : (P865.reqs c')[i]? = some (.sweep n' t1 u1)) {z}
    (hz : mosaicState x n (requestStep x P (P865.reqs c) m n u) = some z) :
    ∃ q : BoundaryPort, endOf (labels x P c.key.requests m q) false = some z.frame.active ∧ ∀ v, endOf (labels x' P' c'.key.requests m' q) false = some v → IsA x' n' (requestStep x' P' (P865.reqs c') m' n' u1) v := by
  have pos : requestStep x P (P865.reqs c) m n t < requestStep x P (P865.reqs c) m n u := ((adm_of hx.1).valid i _ hi).2.2.2.2.2.1
  have pos' : requestStep x' P' (P865.reqs c') m' n' t1 < requestStep x' P' (P865.reqs c') m' n' u1 := ((adm_of hx'.1).valid i _ hi').2.2.2.2.2.1
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.1 ((adm_of hx'.1).valid i _ hi').2.2.1
  have hz' : mosaicState x' n' (requestStep x' P' (P865.reqs c') m' n' u1) = some z' := hz'
  have M : Mate c c' n n' := mate_address K.form hi hi'
  have hu : SameTime u u1 := (K.form.form i _ _ hi hi').1.2
  have S := marks_separate hx'
  obtain ⟨I, J, ⟨i0, T, h0, hC⟩, hS', -⟩ := K.normal.form.chains n ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
  have fin : ∀ {o}, o = some z'.frame.active → ∀ v, o = some v → IsA x' n' (requestStep x' P' (P865.reqs c') m' n' u1) v := fun h v hv => ⟨z', hz', Option.some.inj (h.symm.trans hv)⟩
  rcases P1883.next_op hC (hS' i t u hi) hi with rfl | ⟨j, u', hj⟩ | ⟨j, r, rfl, hj, hr, ha⟩
  · -- a terminal
    obtain ⟨r2, k1, k2, -⟩ := form_get K.form h0
    cases r2 <;> first | exact k2.elim | skip
    rename_i b T2
    obtain rfl : n' = b := (mate_inj K.form M (mate_address K.form h0 k1)).1 rfl
    obtain rfl := (time_glue S hu k2 hi' k1 (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times])).1
    exact ⟨(i0, false, 0), head_term h0 (by omega) hz, fin (head_term k1 (by omega) hz')⟩
  · -- a sweep
    obtain ⟨r2, k1, k2, -⟩ := form_get K.form hj
    cases r2 <;> first | exact k2.elim | skip
    rename_i b T2 u2
    obtain rfl : n' = b := (mate_inj K.form M (mate_address K.form hj k1)).1 rfl
    obtain rfl := (time_glue S hu k2.1 hi' k1 (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times])).1
    exact ⟨(j, false, 0), head_sweep hx hj hz, fin (head_sweep hx' k1 hz')⟩
  · -- a jump
    subst ha
    obtain rfl : u1 = .beforeJump j := by cases u1 <;> first | exact hu.elim | exact congrArg _ (Eq.symm hu)
    obtain ⟨r2, k1, k2, -⟩ := form_get K.form hj
    obtain rfl : n' = r2.address := (mate_inj K.form M (mate_address K.form hj k1)).1 rfl
    have hr2 : r2.isJump = true := by rw [SR.jump k2]; exact hr
    rw [jump_time hx hj hr] at hz
    by_cases hg : isRing r = true
    · have hm : j ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hj, hg, rfl⟩
      obtain ⟨j', hj', r', g1, g2, g3, g4, g5⟩ := P1883.root_slice hx hm
      obtain ⟨z1, l1, l2, -⟩ := P1883.jump_head hx g1 g3
      rw [g4, g2] at l1
      cases hz.symm.trans l1
      refine ⟨(j', false, 0), l2 g5, fun v hv => ?_⟩
      obtain ⟨r3, q1, q2, -⟩ := form_get K.form g1
      have q3 : r3.address = r2.address := (mate_inj K.form (mate_address K.form g1 q1) M).1 g2
      obtain ⟨z2, k3, -, k4⟩ := P1883.jump_head hx' q1 (by rw [SR.jump q2]; exact g3)
      rw [jump_time hx' k1 hr2, ← (first_two (K.walk _ _ _ _ _ _ hx hx') hm hj').1 g4, ← q3]
      exact ⟨z2, k3, (k4 v hv).symm⟩
    · obtain ⟨z1, l1, l2, -⟩ := P1883.jump_head hx hj hr
      cases hz.symm.trans l1
      refine ⟨(j, false, 0), l2 ?_, fun v hv => ?_⟩
      · unfold MosaicPiece.holdsRoot
        rw [request_eq]
        cases r <;> trivial
      · obtain ⟨z2, k3, -, k4⟩ := P1883.jump_head hx' k1 hr2
        rw [jump_time hx' k1 hr2]
        exact ⟨z2, k3, (k4 v hv).symm⟩

/-- **The position 0 of a source passes over**, for two codes. -/
theorem zeroStep : ZeroStep := by
  rintro c c' K x P m x' P' m' hx hx' ⟨i, o, k⟩ hs (rfl : o = true) v v' a' h1 h2 h
  obtain ⟨hil, hk⟩ := port_shape hs
  obtain ⟨r, hi⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem hil⟩
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  have hi' : (P865.reqs c')[i]? = some r' := hi'
  have pass : (∃ w, (w, 0) ∈ chartInterface x' P' c'.key.requests m' (i, true, k)) → a' = 0 := fun ⟨w, hw⟩ => zero_pass2 K hx hx' hs h1 h2 h hw
  have none : (readMosaicPiece x P (P865.reqs c) m i r).outputs = [] → a' = 0 := fun h0 => by
    rw [P1648.port_read hi] at h1
    erw [h0] at h1
    simp at h1
  have hV := (adm_of hx'.1).valid i r' hi'
  cases r with
  | fresh b => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | bridge b ε => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | terminal b t => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | face b κ => exact ((K.normal.form.plain _ (List.mem_of_getElem? hi) b).2 κ rfl).elim
  | central t u =>
    cases r' <;> first | exact hsr.elim | skip
    obtain ⟨pair, hp⟩ := cut_ex K.normal' hx'
    obtain ⟨-, -, g1, g2, -⟩ := P1648.central_read hi' hV hp
    rcases hk with rfl | rfl
    · exact pass (P1883.zip_zero g1 h2)
    · exact pass (P1883.zip_zero g2 h2)
  | chunk n κ t u =>
    cases r' <;> first | exact hsr.elim | skip
    rcases hk with rfl | rfl
    · exact pass (ring_zero2 K hx hx' hi hi' rfl rfl h1)
    · obtain ⟨_, _, _, _, -, -, -, -, -, -, g, -⟩ := P1648.face_read hi' rfl hV
      exact pass (P1883.zip_zero g h2)
  | sweep n t u =>
    cases r' <;> first | exact hsr.elim | skip
    obtain ⟨w, hw, H, h3⟩ := P1883.sweep_out hx hi hk h1
    obtain ⟨w', hw', H', h3'⟩ := P1883.sweep_out hx' hi' hk h2
    have hv : v = w.frame.active := by
      rcases P1649.mem_sideLabels.1 h3 with ⟨-, h4⟩ | ⟨g, h4, h5⟩
      · exact h4
      · have := (List.getElem?_eq_some_iff.1 h5).1; omega
    obtain ⟨q, h4, h5⟩ := head_at2 K hx hx' hi hi' hw
    have h6 := h5 _ (near_end2 K hx hx' hs rfl h1 h2 h (q := q) (l := false) (hv ▸ h4))
    rcases P1649.mem_sideLabels.1 h3' with ⟨h7, -⟩ | ⟨g, -, h7⟩
    · exact h7
    · exact (On.not_a H' ⟨w', hw', h7⟩ h6).elim

end CriticalFK.P2070
#print axioms CriticalFK.P2070.zeroStep
