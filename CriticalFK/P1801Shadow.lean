import CriticalFK.P1801Walk

/-! P1801: the class of a slot fixes its type (`shadow_of`), if two realizations walk in step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1801
open I01 S08 P866 P1649 P872 P873 P1514
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i k g h v v' w w' b : ℕ} {n a : S12.Address} {r : MosaicRequest}

/-- The active slot at the start is the source. -/
theorem act_rim (h : IsA x a 0 v) (hne : rim x a ≠ []) : v ∈ rim x a ∧ rimPos x a v = P866.sourceAt x a := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim hw
  obtain ⟨z, hz, rfl⟩ := h
  cases hz.symm.trans (P874.requestState_zero hd)
  have hS : d.sourceIndex < d.disk.boundary.length := by
    have h0 := List.length_pos_of_mem hm
    rw [P656.boundary_length] at h0 ⊢
    exact (P1649.caller_valid d hd).2.2.resolve_right (by omega)
  have h1 : d.disk.boundary[d.sourceIndex]? = some (P874.start x d).frame.active := by
    change _ = some (frameAt d.disk.boundary d.sourceIndex _).active
    rw [P656.frameAt_active _ hS, List.getElem?_eq_getElem hS]; rfl
  obtain ⟨h2, h3⟩ := P1805.rim_place ⟨d, hd, h1⟩
  exact ⟨h2, by rw [h3]; simp [P866.sourceAt, hd]⟩

theorem mem_right : v ∈ rightAt x a ↔ ∃ g, On x a 0 .right g v := by
  unfold rightAt P1649.On
  cases h : mosaicState x a 0 with
  | none => simp
  | some z => simp [List.mem_iff_getElem?, SlotFrame.sideList]

theorem next_prefix {a b : S12.Address} (h : a <+: b) (hne : a ≠ b) : ∃ n, a ++ [n] <+: b := by
  obtain ⟨l, rfl⟩ := h
  cases l with
  | nil => exact (hne (by simp)).elim
  | cons n l => exact ⟨n, l, by simp⟩

/-- A consumed slot at the position 0 has twins at the position 0. -/
theorem zero_twin (hx' : c.Realized x' P' m') (H : OnceAll c x P m) (H' : OnceAll c x' P' m') (ht : (i, false, k) ∈ prts c)
    (hT : Twin c x P m x' P' m' v v') (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, false, k)) (h2 : (v', b) ∈ chartInterface x' P' c.key.requests m' (i, false, k)) : b = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h1)⟩
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    exact P1802.bridge_zero hr h2
  · have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
    have h3 : endOf (labels x P c.key.requests m (i, false, k)) false = some v := by
      change (List.map _ _).head? = _; rw [List.head?_map]; exact P1802.zero_head hr hb h1
    have h4 : (List.map Prod.fst (chartInterface x' P' c.key.requests m' (i, false, k))).head? = some v' := twin_end H H' hT h3
    have h5 := P1802.head_zero hx'.1 hr hb (k := k) (v := v') (by rw [← List.head?_map]; exact h4)
    exact congrArg Prod.snd (once (H'.nodup _ ht) h2 h5 rfl)

/-- Half of the type. -/
theorem half_type (hW : Walk c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hT : Twin c x P m x' P' m' v v')
    (hK : Known c a) (hw : (∃ i r, Work c x i r a) ∨ ∃ s, Known c (child a s)) (hv : v ∈ rim x a) :
    (rimPos x a v < P866.sourceAt x a → rimPos x' a v' < P866.sourceAt x' a) ∧ (v ∈ rightAt x a → v' ∈ rightAt x' a) := by
  have Z := hW.start _ _ _ _ _ _ hx hx' a hw
  obtain ⟨h1, h2⟩ := hW.rims _ _ _ _ _ _ hx hx' a hK _ _ hT hv
  obtain ⟨σ, σ', t0, t1, t2, t3⟩ := Z.act
  obtain ⟨k1, k2⟩ := act_rim t2 (List.ne_nil_of_mem hv)
  obtain ⟨k1', k2'⟩ := act_rim t3 (List.ne_nil_of_mem h1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← k2] at h; rw [← k2']; exact h2 _ _ t0 t1 k1 h
  · obtain ⟨g, hg⟩ := mem_right.1 h
    exact mem_right.2 (Z.side _ _ hT _ _ hg)

theorem shadow_of (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hW : Walk c) (hZ : Zero c) : Shadow c := by
  intro s t hp x P m x' P' m' hx hx' y hy y' hy' hN
  have H := hO _ _ _ hx
  have H' := hO _ _ _ hx'
  obtain ⟨⟨v, a0⟩, ⟨w, b⟩⟩ := y
  obtain ⟨⟨v', a0'⟩, ⟨w', b'⟩⟩ := y'
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain ⟨h1', h2', h3'⟩ := mem_comm.1 hy'
  obtain rfl : w = v := h3
  obtain rfl : w' = v' := h3'
  dsimp only at h1 h2 h1' h2' hN ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h1) (port_lt h2)
  have hT : Twin c x P m x' P' m' w w' := ⟨s, hs, hp.source, _, _, h1, h1', hN⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro rfl; exact hZ _ _ _ _ _ _ hx hx' s hs hp.source _ _ _ h1 h1' hN
  · rintro rfl; exact hZ _ _ _ _ _ _ hx' hx s hs hp.source _ _ _ h1' h1 hN.symm
  · obtain ⟨i, o, k⟩ := t
    obtain rfl : o = false := hp.consumer
    constructor
    · rintro rfl; exact zero_twin hx' H H' ht hT h2 h2'
    · rintro rfl; exact zero_twin hx H' H ht hT.symm h2' h2
  · intro a ha
    obtain ⟨i, o, k⟩ := t
    obtain rfl : o = false := hp.consumer
    obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h2)⟩
    have hadr : adr c (i, false, k) = r.address := by
      unfold adr; rw [show (P866.reqs c)[(i, false, k).1]? = some r from hr]; rfl
    have hK : Known c a := known_of (t := (i, false, k)) hr ha
    refine ⟨⟨fun h => (hW.rims _ _ _ _ _ _ hx hx' a hK _ _ hT h).1, fun h => (hW.rims _ _ _ _ _ _ hx' hx a hK _ _ hT.symm h).1⟩, fun hv hb => ?_⟩
    have hfr := (hS.1 _ _ _ _ _ _ hx hx').fresh a hK
    have hnc : ¬ IsCentral r := by
      rintro ⟨_, _, rfl⟩
      rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
    have hnf : ∀ a, r ≠ .fresh a := by
      rintro a rfl
      rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
    have hw : (∃ i r, Work c x i r a) ∨ ∃ s, Known c (child a s) := by
      rw [hadr] at ha
      by_cases he : a = r.address
      · refine .inl ⟨i, r, hr, he.symm, ?_, fun h => hb ⟨?_, h.2⟩⟩
        · cases r with
          | central t u => exact (hnc ⟨t, u, rfl⟩).elim
          | fresh a => exact (hnf a rfl).elim
          | _ => rfl
        · change (P866.reqs c)[i]? = _; rw [← h.1]; exact hr
      · obtain ⟨j, hj⟩ := next_prefix ha he
        rcases P1805.next_cases a j with ⟨rfl, rfl⟩ | ⟨s, hs⟩
        · exfalso
          obtain ⟨d1, g1, g2⟩ := P865.outer_label (P865.adm_of hx.1) hr hnc h2
          obtain ⟨d, hd⟩ := P865.caller_of ((P865.adm_of hx.1).valid _ _ hr) hnc
          obtain ⟨d0, hd0, hsub⟩ := P865.under_some (P1805.under_prefix (by simp) hj) hd
          exact Set.disjoint_left.1 (P1805.roots_apart hd0) (P1804.dart_of_rim hv g2) (hsub g1)
        · exact .inr ⟨s, r, List.mem_of_getElem? hr, hs ▸ hj⟩
    have hw' : (∃ i r, Work c x' i r a) ∨ ∃ s, Known c (child a s) := by
      rcases hw with ⟨i, r, q1, q2, q3, q4⟩ | hw
      · exact .inl ⟨i, r, q1, q2, q3, by rw [← hfr]; exact q4⟩
      · exact .inr hw
    have hv' := (hW.rims _ _ _ _ _ _ hx hx' a hK _ _ hT hv).1
    obtain ⟨e1, e2⟩ := half_type hW hx hx' hT hK hw hv
    obtain ⟨e3, e4⟩ := half_type hW hx' hx hT.symm hK hw' hv'
    exact ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩

end CriticalFK.P1801
