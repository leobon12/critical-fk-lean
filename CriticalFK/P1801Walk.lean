import CriticalFK.P1801Roles
import CriticalFK.P1805
import CriticalFK.P1338Main

/-! P1801: two realizations of a code walk in step. `Twin`: two slots of one source interface with the same class. `Walk`: at the beginning of every operation
twins stand on the same side of the caller, in the same order. Proved here: then the class of a slot fixes its consumer (`Eaten`, `eaten_of`) and its type
(`shadow_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1801
open I01 S08 P866 P1649 P872 P873 P1514
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i k g h v v' w w' b : ℕ} {n a : S12.Address} {r : MosaicRequest}

section defs
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks)

/-- Two slots of ONE source interface with the same place among the ends of all interfaces. -/
def Twin (v v' : ℕ) : Prop := ∃ s ∈ prts c, s.2.1 = true ∧ ∃ a a', (v, a) ∈ chartInterface x P c.key.requests m s ∧ (v', a') ∈ chartInterface x' P' c.key.requests m' s ∧
  Near c s x P m a x' P' m' a'

/-- `v` is the first or the last label of an interface. -/
def IsEnd (v : ℕ) : Prop := ∃ q ∈ prts c, ∃ l, endOf (labels x P c.key.requests m q) l = some v

/-- The caller `n` at the step `T` of the first sample and at the step `T'` of the second one: the active slots are ends and twins, twins stand on the same
side, and a slot above an end has its twin above this end. (Two slots of the same class may change their order.) -/
structure SameAt (n : S12.Address) (T T' : ℕ) : Prop where
  act : ∃ e e', IsEnd c x P m e ∧ Twin c x P m x' P' m' e e' ∧ IsA x n T e ∧ IsA x' n T' e'
  side : ∀ v v', Twin c x P m x' P' m' v v' → ∀ σ g, On x n T σ g v → ∃ g', On x' n T' σ g' v'
  order : ∀ e e' v v', IsEnd c x P m e → Twin c x P m x' P' m' e e' → Twin c x P m x' P' m' v v' → ∀ σ h h' g g', On x n T σ h e → On x' n T' σ h' e' →
    On x n T σ g v → On x' n T' σ g' v' → h < g → h' < g'

/-- The request number `i` is an operation of the caller `n`, and not a fresh disk retained at its birth. -/
def Work (i : ℕ) (r : MosaicRequest) (n : S12.Address) : Prop :=
  (P865.reqs c)[i]? = some r ∧ r.address = n ∧ moves r = true ∧ ¬ (r = .terminal n .start ∧ P866.freshAt x n = some true)
end defs

/-- **Two realizations walk in step.** -/
structure Walk (c : FiniteChartCode) : Prop where
  ops : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ i r n, Work c x i r n →
    SameAt c x P m x' P' m' n (firstAt x P m (P865.reqs c) i) (firstAt x' P' m' (P865.reqs c) i)
  start : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ n, ((∃ i r, Work c x i r n) ∨ ∃ s, Known c (child n s)) → SameAt c x P m x' P' m' n 0 0
  rims : ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ a, Known c a → ∀ v v', Twin c x P m x' P' m' v v' → v ∈ rim x a →
    v' ∈ rim x' a ∧ ∀ e e', IsEnd c x P m e → Twin c x P m x' P' m' e e' → e ∈ rim x a → rimPos x a v < rimPos x a e → rimPos x' a v' < rimPos x' a e'

/-- The position 0 of a source passes over. -/
def Zero (c : FiniteChartCode) : Prop :=
  ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ s ∈ prts c, s.2.1 = true → ∀ v v' a', (v, 0) ∈ chartInterface x P c.key.requests m s →
    (v', a') ∈ chartInterface x' P' c.key.requests m' s → Near c s x P m 0 x' P' m' a' → a' = 0

/-- **Every slot which a caller meets lies in a source interface**: at the beginning of its operations, and on its rim. -/
structure Cover (c : FiniteChartCode) : Prop where
  ops : ∀ x P m, c.Realized x P m → ∀ i r n, (P865.reqs c)[i]? = some r → r.address = n → moves r = true → ∀ v, Bd x n (firstAt x P m (P865.reqs c) i) v →
    ∃ s ∈ prts c, s.2.1 = true ∧ v ∈ labels x P c.key.requests m s
  rims : ∀ x P m, c.Realized x P m → ∀ a, Known c a → ∀ v ∈ rim x a, ∃ s ∈ prts c, s.2.1 = true ∧ v ∈ labels x P c.key.requests m s

/-- **The class fixes the consumer.** -/
def Eaten (c : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m x' P' m', c.Realized x P m → c.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, ∀ u ∈ chartInterface x' P' c.key.requests m' s,
    Near c s x P m y.1.2 x' P' m' u.2 → ∃ b, (u.1, b) ∈ chartInterface x' P' c.key.requests m' t

theorem Twin.symm (h : Twin c x P m x' P' m' v v') : Twin c x' P' m' x P m v' v := by
  obtain ⟨s, h1, h2, a, a', h3, h4, h5⟩ := h
  exact ⟨s, h1, h2, a', a, h4, h3, h5.symm⟩

/-- The partner of an end is this end. -/
theorem near_end {s q : BoundaryPort} (H : OnceAll c x P m) (H' : OnceAll c x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true) {a a' : ℕ}
    (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (v', a') ∈ chartInterface x' P' c.key.requests m' s) (h : Near c s x P m a x' P' m' a')
    {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some v) : endOf (labels x' P' c.key.requests m' q) l = some v' := by
  have h3 := h q l
  unfold endAt at h3
  unfold labels at he ⊢
  rw [he, Option.bind_some, find_mem (H.nodup s hs) h1] at h3
  simp only [Option.map_some] at h3
  rw [compare_eq_iff_eq.2 rfl] at h3
  cases h4 : endOf ((chartInterface x' P' c.key.requests m' q).map Prod.fst) l with
  | none => rw [h4] at h3; cases h3
  | some e =>
    rw [h4, Option.bind_some] at h3
    cases h5 : (chartInterface x' P' c.key.requests m' s).find? fun u => u.1 = e with
    | none => rw [h5] at h3; cases h3
    | some u =>
      rw [h5] at h3
      simp only [Option.map_some, Option.some.injEq] at h3
      have h6 : u.2 = a' := compare_eq_iff_eq.1 h3.symm
      have h7 := at_pos (H'.sorted s hs ho) (List.mem_of_find?_eq_some h5) h2 h6
      have h8 : u.1 = e := by simpa using List.find?_some h5
      rw [← h8, h7]

theorem twin_end {q : BoundaryPort} (H : OnceAll c x P m) (H' : OnceAll c x' P' m') (h : Twin c x P m x' P' m' v v') {l : Bool}
    (he : endOf (labels x P c.key.requests m q) l = some v) : endOf (labels x' P' c.key.requests m' q) l = some v' := by
  obtain ⟨s, h1, h2, a, a', h3, h4, h5⟩ := h
  exact near_end H H' h1 h2 h3 h4 h5 he

/-- An end which lies in a source interface has a twin. -/
theorem end_twin {q s : BoundaryPort} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (H : OnceAll c x P m) (H' : OnceAll c x' P' m') (hs : s ∈ prts c) (ho : s.2.1 = true)
    (hv : v ∈ labels x P c.key.requests m s) (hq : q ∈ prts c) {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some v) :
    ∃ v', Twin c x P m x' P' m' v v' ∧ endOf (labels x' P' c.key.requests m' q) l = some v' := by
  obtain ⟨v', h1⟩ := match_ex hx hx' hs (ends_mem hq he).1
  obtain ⟨⟨_, a⟩, h2, rfl⟩ := List.mem_map.1 hv
  obtain ⟨⟨_, a'⟩, h3, rfl⟩ := List.mem_map.1 (match_mem hx hx' hs h1 hv)
  exact ⟨_, ⟨s, hs, ho, a, a', h2, h3, match_near hx hx' H H' hs ho h1 h2 h3⟩, match_end hx hx' hq (H.nodup q hq) (H'.nodup q hq) h1 he⟩

/-- Above a slot which is gone everything is gone. -/
theorem above (H : Alive x n) {T U : ℕ} (hTU : T < U) (hU : ∃ z, mosaicState x n U = some z) {σ : F14.Side} (h1 : On x n T σ h w) (h2 : On x n T σ g v) (hh : h < g)
    (hw : ¬ Bd x n U w) : ¬ Bd x n U v := by
  intro hv
  refine hw ((h1.later H hTU hU).1.2 (.inl ?_))
  obtain ⟨k1, k2⟩ := h2.later H hTU hU
  rcases k1.1 hv with k | k
  · omega
  · have := k2 k; omega

/-- A consumed interface of a sweep or a ring: the slots of one side at the step `T` which are gone at the step `U`. -/
structure Gone (x : PalmSample) (n : S12.Address) (T U : ℕ) (k : ℕ) (I : List (ℕ × ℕ)) : Prop where
  alive : Alive x n
  lt : T < U
  now : ∃ z, mosaicState x n T = some z
  next : ∃ z, mosaicState x n U = some z
  mem : ∀ v b, (v, b) ∈ I → b ≠ 0 → ∃ g, On x n T (sd k) g v ∧ g + b = sideLen x n T (sd k) ∧ ¬ Bd x n U v
  back : I ≠ [] → ∀ v g, On x n T (sd k) g v → ¬ Bd x n U v → ∃ b, (v, b) ∈ I

theorem gone_of {z zU : PeelState (ST1.representative x.2.1.1.1)} {T U : ℕ} {E : List ℕ} (H : Alive x n) (hTU : T < U) (hz : mosaicState x n T = some z) (hU : mosaicState x n U = some zU)
    (hE : ∀ v ∈ z.disk.boundary, v ∈ E ↔ v ∈ zU.disk.boundary) (hk : k = 0 ∨ k = 1) {I : List (ℕ × ℕ)} (hI : I = ((z.freshSides E)[k]?).getD [] ∨ I = []) : Gone x n T U k I := by
  have bd : ∀ {v σ g}, On x n T σ g v → v ∈ z.disk.boundary := fun h => by
    obtain ⟨z', h1, h2⟩ := h.bd H
    cases hz.symm.trans h1; exact h2
  refine ⟨H, hTU, ⟨z, hz⟩, ⟨zU, hU⟩, fun v b hv hb => ?_, fun hne v g hv hg => ?_⟩
  · rcases hI with rfl | rfl
    swap
    · cases hv
    obtain ⟨h1, h2⟩ := P1793.fresh_mem hk hv
    rcases mem_sideLabels.1 h1 with ⟨h3, -⟩ | ⟨g, h3, h4⟩
    · exact (hb h3).elim
    · have hO : On x n T (sd k) g v := ⟨z, hz, h4⟩
      refine ⟨g, hO, by rw [sideLen_eq hz]; exact h3, ?_⟩
      rintro ⟨z', h5, h6⟩
      cases hU.symm.trans h5
      exact h2 ((hE v (bd hO)).2 h6)
  · rcases hI with rfl | rfl
    swap
    · exact (hne rfl).elim
    obtain ⟨z', h1, h2⟩ := id hv
    cases hz.symm.trans h1
    have hl := (List.getElem?_eq_some_iff.1 h2).1
    have e : ((z.freshSides E)[k]?).getD [] = (sideLabels z.frame (sd k)).filter fun a => a.1 ∉ E := by rcases hk with rfl | rfl <;> rfl
    refine ⟨(z.frame.sideList (sd k)).length - g, ?_⟩
    rw [e]
    refine List.mem_filter.2 ⟨mem_sideLabels.2 (.inr ⟨g, by omega, h2⟩), ?_⟩
    simpa using fun h3 => hg ⟨zU, hU, (hE v (bd hv)).1 h3⟩

/-- Sweeps and rings have such interfaces. -/
theorem gone_at (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some r) (hr : r.isSweep = true ∨ isRing r = true) (hk : k = 0 ∨ k = 1) :
    ∃ U, Gone x r.address (firstAt x P m (P865.reqs c) i) U k (chartInterface x P c.key.requests m (i, false, k)) := by
  have hv := (adm_of hx.1).valid i r hi
  rcases hr with hr | hr
  · cases r with
    | sweep a t u =>
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
      obtain ⟨zU, hU⟩ := Option.isSome_iff_exists.1 hv.2.2.1
      have hlt : requestStep x P (P865.reqs c) m a t < requestStep x P (P865.reqs c) m a u := hv.2.2.2.2.2.1
      change mosaicState x a (requestStep x P (P865.reqs c) m a t) = some z at hz
      change mosaicState x a (requestStep x P (P865.reqs c) m a u) = some zU at hU
      have hlen := P1374.state_length (by rw [hU]; rfl : (mosaicState x a (requestStep x P (P865.reqs c) m a u)).isSome)
      have H : Alive x a := P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen))
      rw [firstAt_eq hi]
      exact ⟨_, gone_of H hlt hz hU (fun v _ => Iff.rfl) hk (.inl (P1684.sweep_get hi k hz hU))⟩
    | _ => cases hr
  · have hj := (P865.ring_jump hr).1
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi hj hv
    have H : Alive x r.address := P1793.alive_step k3
    obtain ⟨d, hd⟩ := H.1
    obtain ⟨z', hz', hpe, -, -, hn⟩ := step_data hd k3
    cases k2.symm.trans hz'
    obtain ⟨_, e', _, s, runs, -, h1, -, -, -, hs, -⟩ := P865.ring_read hr hv
    cases k3.symm.trans h1
    rw [firstAt_eq hi]
    refine ⟨_, gone_of (E := e.after.disk.boundary ++ e.child.boundary) H (Nat.lt_succ_self _) k2 hn (fun v hv => ?_) hk ?_⟩
    · rw [List.mem_append]
      refine or_iff_left fun h => ?_
      exact P961.face_child_new hpe (P799.oldBoundary_of_subset hpe.1.1 fun t ht => ht) hs v h hv
    · have e1 : (readMosaicPiece x P (P865.reqs c) m i r).inputs = if (readMosaicPiece x P (P865.reqs c) m i r).holdsRoot
          then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
      rw [P1647.interface_eq x P hi]
      simp only [Bool.false_eq_true, ite_false, e1]
      split_ifs
      · exact .inl rfl
      · exact .inr (by simp)

/-- What a terminal reads, if it is not a fresh disk retained at its birth. -/
theorem stop_read (hx : c.Realized x P m) {t : MosaicTime} (hi : (P865.reqs c)[i]? = some (.terminal n t)) (hf : ¬ (t = .start ∧ P866.freshAt x n = some true))
    (hk : k = 0 ∨ k = 1) : ∃ z, mosaicState x n (firstAt x P m (P865.reqs c) i) = some z ∧ (∀ v b, (v, b) ∈ chartInterface x P c.key.requests m (i, false, k) →
      (v, b) ∈ sideLabels z.frame (sd k) ∨ k = 0 ∧ v = z.frame.target ∧ endOf (labels x P c.key.requests m (i, false, k)) true = some v) ∧
      ∀ v b, (v, b) ∈ sideLabels z.frame (sd k) → (v, b) ∈ chartInterface x P c.key.requests m (i, false, k) := by
  have hv := (adm_of hx.1).valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  change mosaicState x n (requestStep x P (P865.reqs c) m n t) = some z at hz
  refine ⟨z, by rw [firstAt_eq hi]; exact hz, ?_⟩
  have e := stop_ports (x := x) (P := P) (m := m) hi k hz
  have h0 : ¬ (requestStep x P (P865.reqs c) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true) := by
    rintro ⟨h1, h2⟩
    have h3 : t = .start := by
      by_contra h
      have h4 := hv.2.2.2
      rw [request_eq] at h4
      have h5 : 0 < requestStep x P (P865.reqs c) m n t := h4.2 h
      omega
    refine hf ⟨h3, ?_⟩
    unfold P866.freshAt
    cases hc : mosaicCaller x n with
    | none => rw [hc] at h2; simp at h2
    | some d => rw [hc] at h2; simpa using h2
  rw [ite_eq_right h0] at e
  rcases hk with rfl | rfl
  · have e' : chartInterface x P c.key.requests m (i, false, 0) = (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx := e
    refine ⟨fun v b h => ?_, fun v b h => ?_⟩
    · rw [e'] at h
      rcases (P1338.left_target z).1 h with h | ⟨h, -⟩
      · exact .inl h
      · refine .inr ⟨rfl, h, ?_⟩
        change (labels _ _ _ _ _).getLast? = _
        unfold labels
        rw [e', List.zipIdx_map_fst, h]; exact List.getLast?_concat
    · rw [e']; exact (P1338.left_target z).2 (.inl h)
  · have e' : chartInterface x P c.key.requests m (i, false, 1) = sideLabels z.frame .right := e
    exact ⟨fun v b h => .inl (by rw [e'] at h; exact h), fun v b h => by rw [e']; exact h⟩

/-- A slot which is no end stands at a side when its consumer begins. -/
theorem inner_pos (hx : c.Realized x P m) (H : OnceAll c x P m) (hq : (i, false, k) ∈ prts c) (hv : (v, b) ∈ chartInterface x P c.key.requests m (i, false, k))
    (hn : ∀ l, endOf (labels x P c.key.requests m (i, false, k)) l ≠ some v) : b ≠ 0 := by
  rintro rfl
  obtain ⟨l, hl⟩ := zero_end hx H hq hv
  exact hn l hl

/-- The last label stands at the last position. -/
theorem last_pos {I : List (ℕ × ℕ)} (hs : I.Pairwise fun u v => u.2 < v.2) {ℓ : ℕ} (hl : (I.map Prod.fst).getLast? = some ℓ) (hv : (v, b) ∈ I) (hne : v ≠ ℓ) :
    ∃ d, (ℓ, d) ∈ I ∧ b < d := by
  rw [List.getLast?_map] at hl
  obtain ⟨⟨_, d⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨I', rfl⟩ := List.getLast?_eq_some_iff.1 h1
  refine ⟨d, by simp, ?_⟩
  rcases List.mem_append.1 hv with h | h
  · exact (List.pairwise_append.1 hs).2.2 _ h _ (List.mem_singleton_self _)
  · simp only [List.mem_singleton] at h
    exact (hne (congrArg Prod.fst h)).elim

theorem eaten_of (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hW : Walk c) (hC : Cover c) : Eaten c := by
  intro s t hp x P m x' P' m' hx hx' y hy u hu hN
  have H := hO _ _ _ hx
  have H' := hO _ _ _ hx'
  obtain ⟨⟨v, a⟩, ⟨w, b⟩⟩ := y
  obtain ⟨v', a'⟩ := u
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain rfl : w = v := h3
  dsimp only at h1 h2 hN ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h1) (port_lt h2)
  have hT : Twin c x P m x' P' m' w v' := ⟨s, hs, hp.source, a, a', h1, hu, hN⟩
  obtain ⟨i, o, k⟩ := t
  obtain rfl : o = false := hp.consumer
  have hk : k = 0 ∨ k = 1 := hp.consumer_kind
  have back : v' ∈ labels x' P' c.key.requests m' (i, false, k) → ∃ b, (v', b) ∈ chartInterface x' P' c.key.requests m' (i, false, k) := fun h => by
    obtain ⟨⟨_, b⟩, h4, rfl⟩ := List.mem_map.1 h; exact ⟨b, h4⟩
  by_cases hend : ∃ l, endOf (labels x P c.key.requests m (i, false, k)) l = some w
  · obtain ⟨l, hl⟩ := hend
    exact back (ends_mem ht (twin_end H H' hT hl)).2
  push Not at hend
  have hb := inner_pos hx H ht h2 hend
  obtain ⟨r, hi⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h2)⟩
  have nil : (readMosaicPiece x P (P865.reqs c) m i r).inputs = [] → False := fun h => by
    rw [P1647.interface_eq x P hi] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).inputs = [] from h] at h2
    simp at h2
  by_cases hg : r.isSweep = true ∨ isRing r = true
  · obtain ⟨U, G⟩ := gone_at hx hi hg hk
    obtain ⟨U', G'⟩ := gone_at hx' hi hg hk
    have hmv : moves r = true := by rcases hg with hg | hg <;> cases r <;> first | rfl | cases hg
    have hw : Work c x i r r.address := ⟨hi, rfl, hmv, fun h => by rw [h.1] at hg; rcases hg with hg | hg <;> cases hg⟩
    have W := hW.ops _ _ _ _ _ _ hx hx' i r _ hw
    obtain ⟨g, g1, g2, g3⟩ := G.mem _ _ h2 hb
    -- the last label
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (labels x P c.key.requests m (i, false, k)).getLast? = some ℓ := by
      cases h : (labels x P c.key.requests m (i, false, k)).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at h; exact (List.not_mem_nil (h ▸ List.mem_map.2 ⟨_, h2, rfl⟩ : w ∈ [])).elim
      | some ℓ => exact ⟨ℓ, rfl⟩
    have hsort : ∀ {x P m}, (chartInterface x P c.key.requests m (i, false, k)).Pairwise fun u v => u.2 < v.2 := fun {x P m} =>
      Thin.sorted (P1802.shape hi (by rintro a ε rfl; rcases hg with hg | hg <;> cases hg) k)
    have hne : w ≠ ℓ := fun h => hend true (h ▸ hℓ)
    obtain ⟨d, d1, d2⟩ := last_pos hsort hℓ h2 hne
    obtain ⟨h, f1, f2, f3⟩ := G.mem _ _ d1 (by omega)
    obtain ⟨s2, q1, q2, q3⟩ := hC.ops x P m hx i r _ hi rfl hmv ℓ (f1.bd G.alive)
    obtain ⟨ℓ', q4, q5⟩ := end_twin hx hx' H H' q1 q2 q3 ht (l := true) hℓ
    obtain ⟨⟨ℓ1, d'⟩, q6, rfl⟩ := List.mem_map.1 (ends_mem ht q5).2
    have hd' : d' ≠ 0 := by
      rintro rfl
      have := P1802.zero_head hi (by rintro a ε rfl; rcases hg with hg | hg <;> cases hg) q6
      have h7 : endOf (labels x' P' c.key.requests m' (i, false, k)) false = some ℓ1 := by
        change (List.map _ _).head? = _; rw [List.head?_map]; exact this
      have h8 : (labels x P c.key.requests m (i, false, k)).head? = some ℓ := twin_end H' H q4.symm h7
      have h9 := P1802.head_zero hx.1 hi (by rintro a ε rfl; rcases hg with hg | hg <;> cases hg) (k := k) (v := ℓ) (by rw [← List.head?_map]; exact h8)
      have := congrArg Prod.snd (once (H.nodup _ ht) h9 d1 rfl)
      dsimp only at this; omega
    obtain ⟨h', f1', -, f3'⟩ := G'.mem _ _ q6 hd'
    obtain ⟨g', g1'⟩ := W.side _ _ hT _ _ g1
    have := W.order _ _ _ _ ⟨_, ht, true, hℓ⟩ q4 hT _ _ _ _ _ f1 f1' g1 g1' (by omega)
    exact G'.back (List.ne_nil_of_mem q6) _ _ g1' (above G'.alive G'.lt G'.next f1' g1' this f3')
  · cases r with
    | sweep => exact (hg (.inl rfl)).elim
    | face => exact (hg (.inr rfl)).elim
    | chunk => exact (hg (.inr rfl)).elim
    | central a b => exact (nil rfl).elim
    | fresh a => exact (nil rfl).elim
    | bridge a ε => exact (hb (P1802.bridge_zero hi h2)).elim
    | terminal n t =>
      by_cases hf : t = .start ∧ P866.freshAt x n = some true
      · obtain ⟨rfl, hf⟩ := hf
        have hK : Known c n := ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩
        have hf' : P866.freshAt x' n = some true := by rw [← (hS.1 _ _ _ _ _ _ hx hx').fresh n hK]; exact hf
        obtain ⟨d, hd, hd2⟩ := Option.map_eq_some_iff.1 hf'
        have h4 := P1793.start_rim hx hi hk h2
        have h5 := (hW.rims _ _ _ _ _ _ hx hx' n hK _ _ hT h4).1
        have e := stop_ports (x := x') (P := P') (m := m') hi k (P874.requestState_zero hd)
        rw [ite_eq_left ⟨rfl, by rw [hd]; exact hd2⟩] at e
        rcases hk with rfl | rfl
        · rw [P1804.rim_eq hd] at h5
          obtain ⟨b', hb'⟩ := List.mem_iff_getElem?.1 h5
          exact ⟨b', by rw [e]; exact List.mk_mem_zipIdx_iff_getElem?.2 hb'⟩
        · have h6 := (P1800.fresh_port hx hi).1 hf
          rw [h6] at h2; cases h2
      · have hf' : ¬ (t = .start ∧ P866.freshAt x' n = some true) := fun h => hf ⟨h.1, by
          rw [(hS.1 _ _ _ _ _ _ hx hx').fresh n ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩]; exact h.2⟩
        obtain ⟨z, z1, z2, -⟩ := stop_read hx hi hf hk
        obtain ⟨z', z1', -, z3'⟩ := stop_read hx' hi hf' hk
        have W := hW.ops _ _ _ _ _ _ hx hx' i _ n ⟨hi, rfl, rfl, fun h => hf ⟨by simpa using h.1, h.2⟩⟩
        rcases z2 _ _ h2 with h | ⟨-, -, h⟩
        · rcases mem_sideLabels.1 h with ⟨h4, -⟩ | ⟨g, -, h4⟩
          · exact (hb h4).elim
          · obtain ⟨g', z'', h5, h6⟩ := W.side _ _ hT _ _ ⟨z, z1, h4⟩
            cases z1'.symm.trans h5
            have := (List.getElem?_eq_some_iff.1 h6).1
            exact ⟨_, z3' _ _ (mem_sideLabels.2 (.inr ⟨g', Nat.add_sub_cancel' this.le, h6⟩))⟩
        · exact (hend true h).elim

end CriticalFK.P1801
