import CriticalFK.P2204Step
import CriticalFK.P1886Same
import CriticalFK.P1886Value

/-! P2204, part 6, one finite map: **between two common slots of a source all slots of the source are on the first rim** (`src_fill`), at the places in between. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2204
open I01 S08 S03 P799 P873 P872 P1649 P1514 P1886
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs pairValue AtBirth freshAt sourceAt rightAt)
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType)
open P965 (rimLen sideLen innerBefore)
open P1793 (sd)
open P1804 (st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a a0 : S12.Address} {Z A : Prop}

/-- The interface of the source. -/
abbrev Src (c : FiniteChartCode) (s : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List (ℕ × ℕ) := chartInterface x P c.key.requests m s

/-- The slots of the source are made at the state T of the caller n on the side σ. -/
structure Made (c : FiniteChartCode) (s : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : S12.Address) (T : ℕ) (σ : F14.Side) (κ ε : ℤ) : Prop where
  alive : Alive x n
  sign : ε = if σ = .left then sgn s.2.2 else -sgn s.2.2
  new : ∀ v e, (v, e) ∈ Src c s x P m → ∃ l z, mosaicState x n l = some z ∧ l ≤ T ∧ v ∉ z.disk.boundary
  bd : ∀ v e, (v, e) ∈ Src c s x P m → Bd x n T v
  not : ∀ v e, (v, e) ∈ Src c s x P m → ¬ IsT x n T v
  dep : ∀ v e, (v, e) ∈ Src c s x P m → Dep x n T σ (κ + ε * e) v

theorem sweep_made (hp : Ports s t) (hx : c.Realized x P m) {t' u'} (hi : (reqs c)[s.1]? = some (.sweep n t' u')) (hne : ∃ v e, (v, e) ∈ Src c s x P m) :
    ∃ T, Made c s x P m n T (sd s.2.2) 0 1 := by
  have A := adm_of hx.1
  have e0 : s = (s.1, true, s.2.2) := by rw [← hp.source]
  obtain ⟨v0, e0', h0⟩ := hne
  unfold Src at h0
  rw [e0] at h0
  obtain ⟨H, -⟩ := P1804.sweep_slot hi (A.valid _ _ hi) hp.source_kind h0
  have key : ∀ v e, (v, e) ∈ Src c s x P m →
      ∃ z w, mosaicState x n (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).first = some z ∧ mosaicState x n (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).last = some w ∧
      (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).first ≤ (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).last ∧ v ∉ z.disk.boundary ∧ v ∈ w.disk.boundary ∧
      (v, e) ∈ sideLabels w.frame (sd s.2.2) := fun v e hv => by
    unfold Src at hv
    rw [e0] at hv
    have h := P1804.sweep_slot hi (A.valid _ _ hi) hp.source_kind hv
    obtain ⟨z, w, s1, s2, s3, s4, h5, h6, -⟩ := h.2
    have hm : (v, e) ∈ sideLabels w.frame (sd s.2.2) := by
      rw [P1647.interface_eq x P hi] at hv
      have ho : (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).outputs = w.freshSides z.disk.boundary := by
        simp only [MosaicPiece.outputs, request_eq, show (readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).before = some z from s1, s3]
      rw [ite_eq_left rfl, ho] at hv
      exact (P1793.fresh_mem hp.source_kind hv).1
    exact ⟨z, w, s1, s2, s4, h5, h6, hm⟩
  refine ⟨(readMosaicPiece x P (reqs c) m s.1 (.sweep n t' u')).last, H, ?_, fun v e hv => ?_, fun v e hv => ?_, fun v e hv => ?_, fun v e hv => ?_⟩
  · rcases hp.source_kind with h | h <;> simp [h, sd, sgn]
  · obtain ⟨z, w, s1, s2, s4, h5, h6, hm⟩ := key v e hv; exact ⟨_, z, s1, s4, h5⟩
  · obtain ⟨z, w, s1, s2, s4, h5, h6, hm⟩ := key v e hv; exact ⟨w, s2, h6⟩
  · obtain ⟨z, w, s1, s2, s4, h5, h6, hm⟩ := key v e hv; exact P1793.labels_target H s2 hm
  · obtain ⟨z, w, s1, s2, s4, h5, h6, hm⟩ := key v e hv
    simpa using P1793.labels_dep s2 hm

theorem outer_made (hp : Ports s t) (hx : c.Realized x P m) {r} (hi : (reqs c)[s.1]? = some r) (hr : isRing r = true) (hk : s.2.2 = 0) (hne : ∃ v e, (v, e) ∈ Src c s x P m) :
    ∃ T σ κ ε, Made c s x P m r.address T σ κ ε := by
  have A := adm_of hx.1
  have e0 : s = (s.1, true, 0) := by rw [← hk, ← hp.source]
  obtain ⟨v0, e0', h0⟩ := hne
  have key : ∀ v e, (v, e) ∈ Src c s x P m → _ := fun v e hv =>
    P1793.outer_dep (δ := e) (v := v) hi hr (A.valid _ _ hi) (by unfold Src at hv; rw [e0] at hv; exact hv)
  obtain ⟨H, z, e, σ, runs, h1, h2, h3, h4, -⟩ := key v0 e0' h0
  have key' : ∀ v e', (v, e') ∈ Src c s x P m → v ∉ z.disk.boundary ∧ Bd x r.address (firstAt x P m (reqs c) s.1 + 1) v ∧ ¬ IsT x r.address (firstAt x P m (reqs c) s.1 + 1) v ∧
      Dep x r.address (firstAt x P m (reqs c) s.1 + 1) σ (if σ = .left then st x P m (reqs c) s.1 + e' - 1 else sp x P m (reqs c) s.1 - 1 - e') v := fun v e' hv => by
    obtain ⟨-, z', e1, σ', runs', h1', h2', h3', h4', h5, h6, h7, h8⟩ := key v e' hv
    cases h1.symm.trans h1'
    cases h2.symm.trans h2'
    rw [h4] at h4'
    cases h4'
    exact ⟨h5, h6, h7, h8⟩
  refine ⟨firstAt x P m (reqs c) s.1 + 1, σ, if σ = .left then (st x P m (reqs c) s.1 : ℤ) - 1 else (sp x P m (reqs c) s.1 : ℤ) - 1, if σ = .left then 1 else -1, H, ?_, fun v e' hv => ⟨_, z, h1, Nat.le_succ _, (key' v e' hv).1⟩,
    fun v e' hv => (key' v e' hv).2.1, fun v e' hv => (key' v e' hv).2.2.1, fun v e' hv => cast (congrArg (fun t => Dep x r.address _ σ t v) ?_) (key' v e' hv).2.2.2⟩
  · simp [hk, sgn]
  · cases σ <;> simp only [reduceCtorEq, ite_true, ite_false] <;> ring

/-- A distance along a side is at least 0; if it is positive and the slot is not the target, the slot stands on the side. -/
theorem dep_on {T : ℕ} {σ : F14.Side} {d : ℤ} {v : ℕ} (h : Dep x n T σ d v) (hT : ¬ IsT x n T v) : d = 0 ∧ IsA x n T v ∨ 0 < d ∧ ∃ g : ℕ, On x n T σ g v ∧ (g : ℤ) = sideLen x n T σ - d := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨g, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact (hT h2).elim
  · have := h2.len; exact .inr ⟨by omega, g, h2, by omega⟩

/-- The first rim is the only one with these properties. -/
theorem first_uniq (F : First c s t a0 Z) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) (h1 : a <+: adr c t) (h2 : y.1.1 ∈ rim x a) (h3 : ∀ b, b <+: a → b ≠ a → y.1.1 ∉ rim x b) : a = a0 := by
  obtain ⟨K, hK⟩ := F.read x P m hx
  obtain ⟨k1, k2, -⟩ := hK y hy
  rcases le_total a.length a0.length with h | h
  · by_contra hne
    exact k2 a (List.prefix_of_prefix_length_le h1 F.pre h) hne h2
  · by_contra hne
    exact h3 a0 (List.prefix_of_prefix_length_le F.pre h1 h) (Ne.symm hne) k1

/-- **All slots of the source between two common ones are on the first rim.** -/
theorem src_fill (F : First c s t a0 Z) (hp : Ports s t) (hx : c.Realized x P m) {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) {v e : ℕ} (hv : (v, e) ∈ Src c s x P m)
    (h1 : y.1.2 < e) (h2 : e < w.1.2) : v ∈ rim x a0 ∧ rimPos x a0 v = rimPos x a0 w.1.1 + sgn s.2.2 * ((e : ℤ) - w.1.2) := by
  have AA := adm_of hx.1
  have e0 : s = (s.1, true, s.2.2) := by rw [← hp.source]
  obtain ⟨K0, hK0⟩ := F.read x P m hx
  have mem : ∀ y ∈ Comm c s t x P m, (y.1.1, y.1.2) ∈ Src c s x P m := fun y hy => (mem_comm.1 hy).1
  -- made on a side
  have made : ∀ {n' T σ κ ε}, Occurs (reqs c) n' → Made c s x P m n' T σ κ ε → v ∈ rim x a0 ∧ rimPos x a0 v = rimPos x a0 w.1.1 + sgn s.2.2 * ((e : ℤ) - w.1.2) := by
    intro n' T σ κ ε hn' D
    obtain ⟨_, _, _, _, b1, ⟨d, hd⟩, b3, _⟩ := comm_data hp hx hy
    have fc : ∀ y ∈ Comm c s t x P m, ((¬ ∃ s, Under (child n' s) (adr c t)) → ∀ a, a <+: adr c t → y.1.1 ∉ rim x a) ∧
        ∀ s, Under (child n' s) (adr c t) → ∀ a, a <+: child n' s → a ≠ child n' s → y.1.1 ∉ rim x a := fun y hy => by
      obtain ⟨l, z, k1, k2, k3⟩ := D.new _ _ (mem y hy)
      obtain ⟨w', h2', h6⟩ := D.bd _ _ (mem y hy)
      obtain ⟨d', h7, h8⟩ := P1647.slot_of h6
      obtain ⟨c1, hc1⟩ := D.alive.1
      exact first_child AA hn' b1 k1 ((state_anti hc1 k2 k1 h2').2 h7) h8 k3
    obtain ⟨s', hs⟩ : ∃ s', Under (child n' s') (adr c t) := by
      by_contra h
      exact (fc y hy).1 h _ F.pre (hK0 y hy).1
    have hr : ∀ y ∈ Comm c s t x P m, y.1.1 ∈ rim x (child n' s') := fun y hy => by
      obtain ⟨_, _, _, _, _, ⟨d, hd⟩, b3, _⟩ := comm_data hp hx hy
      exact P1793.rim_below D.alive (D.bd _ _ (mem y hy)) hs hd b3
    obtain rfl : child n' s' = a0 := first_uniq F hx hy (P1804.prefix_of_under hs) (hr y hy) ((fc y hy).2 _ hs)
    have hl : T ≤ birthStep x n' s' := by
      obtain ⟨d', hd', hsub⟩ := under_some hs hd
      obtain ⟨e, he, h3, -⟩ := child_rel D.alive ⟨d', hd'⟩
      exact not_lt.1 fun h => (h3 _ (b3.imp fun _ h => ⟨hsub h.1, h.2⟩)).2 _ h (D.bd _ _ (mem y hy))
    have on : ∀ v e, (v, e) ∈ Src c s x P m → v ∈ rim x (child n' s') → ∃ g : ℕ, On x n' T σ g v ∧ (g : ℤ) = sideLen x n' T σ - (κ + ε * e) := fun v e hv hr => by
      rcases dep_on (D.dep _ _ hv) (D.not _ _ hv) with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, _, _, _, -, -, h5, -⟩ := P1804.bridge_slot D.alive (D.bd _ _ hv) hr hl
        exact (h5.not_a D.alive h).elim
      · exact h
    obtain ⟨gy, oy, ey⟩ := on _ _ (mem y hy) (hr y hy)
    obtain ⟨gw, ow, ew⟩ := on _ _ (mem w hw) (hr w hw)
    have hε : ε = 1 ∨ ε = -1 := by
      rw [D.sign]; rcases sgn_cases s.2.2 with h | h <;> rw [h] <;> split_ifs <;> simp
    have ly := oy.len
    have lw := ow.len
    have pos : 0 < κ + ε * e := by rcases hε with rfl | rfl <;> omega
    obtain ⟨gv, ov, ev⟩ : ∃ g : ℕ, On x n' T σ g v ∧ (g : ℤ) = sideLen x n' T σ - (κ + ε * e) := by
      rcases dep_on (D.dep _ _ hv) (D.not _ _ hv) with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    have hvr : v ∈ rim x (child n' s') := by
      rcases hε with rfl | rfl
      · exact kid_between D.alive hl ow oy ov (by omega) (by omega) (hr w hw) (hr y hy)
      · exact kid_between D.alive hl oy ow ov (by omega) (by omega) (hr y hy) (hr w hw)
    refine ⟨hvr, ?_⟩
    obtain ⟨e1, σ1, k1, g1, q1, q2, q3, q4⟩ := P1804.bridge_slot D.alive (D.bd _ _ hv) hvr hl
    obtain ⟨e2, σ2, k2, g2, r1, r2, r3, r4⟩ := P1804.bridge_slot D.alive (D.bd _ _ (mem w hw)) (hr w hw) hl
    cases q1.symm.trans r1
    rw [q2] at r2
    cases r2
    obtain ⟨rfl, rfl⟩ := q3.uniq D.alive ov
    obtain ⟨-, rfl⟩ := r3.uniq D.alive ow
    have hsg := D.sign
    rw [q4, r4]
    split_ifs at hsg ⊢ <;> rcases sgn_cases s.2.2 with h | h <;> rw [h] at hsg ⊢ <;> subst hsg <;> omega
  -- made on a rim
  have ring : ∀ {a' : S12.Address} {K : ℤ}, a' <+: adr c t → (∀ b, b <+: a' → b ≠ a' → y.1.1 ∉ rim x b) →
      (∀ v e, (v, e) ∈ Src c s x P m → v ∈ rim x a' ∧ (0 < e → rimPos x a' v = K + sgn s.2.2 * e)) → v ∈ rim x a0 ∧ rimPos x a0 v = rimPos x a0 w.1.1 + sgn s.2.2 * ((e : ℤ) - w.1.2) := by
    intro a' K k1 k2 k3
    obtain rfl : a' = a0 := first_uniq F hx hy k1 (k3 _ _ (mem y hy)).1 k2
    refine ⟨(k3 _ _ hv).1, ?_⟩
    rw [(k3 _ _ hv).2 (by omega), (k3 _ _ (mem w hw)).2 (by omega)]; ring
  have hne : ∃ v e, (v, e) ∈ Src c s x P m := ⟨v, e, hv⟩
  obtain ⟨r, hi, hr⟩ := source_kinds hp hx hy
  have Hs : ∀ v e, (v, e) ∈ Src c s x P m → (v, e) ∈ chartInterface x P c.key.requests m (s.1, true, s.2.2) := fun v e h => by
    unfold Src at h; rwa [e0] at h
  rcases hr with ⟨t', u', rfl⟩ | ⟨n', t', u', rfl⟩ | hr
  · obtain ⟨_, _, _, _, _, ⟨d, hd⟩, ⟨d1, k1, k2⟩, _⟩ := comm_data hp hx hy
    obtain ⟨pair, hq⟩ := cut_of hd
    obtain ⟨h1', h2', h3, h4, -⟩ := P1648.central_read (P := P) hi (AA.valid _ _ hi) (pair := pair) hq
    rcases hp.source_kind with hk | hk
    · refine ring (a' := []) (K := ⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊) List.nil_prefix (fun b h h' => (h' (List.prefix_nil.1 h)).elim) fun v e hv => ?_
      have h9 := Hs v e hv
      rw [hk] at h9
      erw [h3] at h9
      have hlen : pair.1.boundary.length = palmBlue x := by rw [P656.boundary_length, (P874.central_split x hq).2.1]
      obtain ⟨h5, h6⟩ := P1804.arc_entry h9 fun r _ h => by rw [hlen]; exact h.trans_le h2'
      have h7 : Rim x [] (⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊ + e) v := ⟨freshCaller x.2.1 pair.1 true, by simp [mosaicCaller, hq], h6⟩
      refine ⟨P1804.rim_mem h7, fun _ => ?_⟩
      rw [P1804.rimPos_eq h7, hk]; simp [sgn]
    · have hlen : pair.2.boundary.length = palmRed x := by rw [P656.boundary_length, (P874.central_split x hq).2.2.1]
      have hb : innerBefore (centralPanel x) (palmBlue x) = palmRed x := (P1646.Gap5_of.1 x pair hq).2 (by omega)
      have hw : innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m u'⌋₊ ≤ palmRed x := hb ▸ P1648.inner_mono _ h2'
      have key : ∀ v e, (v, e) ∈ Src c s x P m → v ∈ rim x [0] ∧ (0 < e → rimPos x [0] v = ((palmRed x : ℤ) - innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m t'⌋₊) + sgn s.2.2 * e) := by
        intro v e hv
        have h9 := Hs v e hv
        rw [hk] at h9
        erw [h4] at h9
        obtain ⟨h5, h6⟩ := P1804.arc_entry h9 fun r _ h => by rw [hlen]; exact Nat.mod_lt _ (by omega)
        have h7 : Rim x [0] _ v := ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hq, descendMosaicCaller], h6⟩
        refine ⟨P1804.rim_mem h7, fun h0 => ?_⟩
        rw [P1804.rimPos_eq h7, turn (h5.trans_le hw), ite_eq_right (by omega), hk]; simp [sgn]
      have hy1 := (key _ _ (mem y hy)).1
      have hn : [0] <+: adr c t := by
        rcases under_root (adr c t) with h | h
        · exact (Set.disjoint_left.1 (P1804.roots_disjoint hd) ((under_some h hd).choose_spec.2 k1) (P1804.dart_of_rim hy1 k2)).elim
        · exact P1804.prefix_of_under h
      refine ring hn (fun a h h' h3 => ?_) key
      obtain rfl : a = [] := by
        have h4 := h.length_le
        by_contra h5
        have h6 := List.length_pos_iff.2 h5
        exact h' (h.eq_of_length (by simp only [List.length_cons, List.length_nil] at *; omega))
      exact Set.disjoint_left.1 (P1804.roots_disjoint hd) (P1804.dart_of_rim h3 k2) (P1804.dart_of_rim hy1 k2)
  · obtain ⟨T, D⟩ := sweep_made hp hx hi hne
    exact made (P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h)) D
  · have hocc : Occurs (reqs c) r.address := P1514.occurs_of hi (ring_jump hr).2
    rcases hp.source_kind with hk | hk
    · obtain ⟨T, σ, κ, ε, D⟩ := outer_made hp hx hi hr hk hne
      exact made hocc D
    · have key := fun v e hv => inner_slot hx hi hr (hk ▸ Hs v e hv)
      obtain ⟨_, _, _, _, b1, b2, b3, _⟩ := comm_data hp hx hy
      obtain ⟨z, e1, side, runs, a1, a2, a3, a4, a5, ⟨d, a6, a7⟩, u, a8, a9, a10⟩ := key _ _ (mem y hy)
      have fc := first_child AA hocc b1 a1 a6 a7 a5
      obtain ⟨s', hs⟩ : ∃ s', Under (child r.address s') (adr c t) := by
        by_contra h
        exact fc.1 h _ F.pre (hK0 y hy).1
      obtain ⟨d', hd', hde⟩ := ring_child a2 a4 hs b2 b3
      refine ring (a' := child r.address s') (K := (e1.child.boundary.length : ℤ) - u) (P1804.prefix_of_under hs) (fc.2 _ hs) fun v e hv => ?_
      obtain ⟨z', e1', side', runs', -, a2', a3', -, -, -, u', a8', a9', a10'⟩ := key v e hv
      cases a2.symm.trans a2'
      rw [a3] at a3'
      cases a3'
      obtain rfl : u = u' := by have := a8.trans a8'.symm; exact_mod_cast this
      have hR : Rim x (child r.address s') _ v := ⟨d', hd', by rw [hde]; exact a10'⟩
      refine ⟨P1804.rim_mem hR, fun h0 => ?_⟩
      rw [P1804.rimPos_eq hR, turn a9', ite_eq_right (by omega), hk]; simp [sgn]

end CriticalFK.P2204
