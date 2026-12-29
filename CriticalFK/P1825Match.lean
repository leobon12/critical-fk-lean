import CriticalFK.P1825Pair
import CriticalFK.P1825Limit

/-! P1825: MATCHING. Induction on the address: a caller c below the entry and a caller q below the question in the same disk; the next
caller of the way is cut off by a step which q makes too, so it has a twin below q; below a caller with a new source the two trees are
equal. No hypotheses, no probability. -/
noncomputable section
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 S03 S08 P656 P659
open P1558 (Twin same_boundary)
open P1291 (Ready)
open P1294 (nodeLabels nodeLife nodePath)
open P1295 (nodePerim)

variable {k : ℕ} {x : FiniteSample k}

/-! ### Children -/

theorem old_form {c : FanCaller (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
    (h : (detachedCaller x c e).fresh = false) : detachedCaller x c e =
      ⟨e.child, c.poolKey, c.originalRim, c.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face s runs => cases h
  | bridge s j =>
    by_cases he : c.eligible.filter (· ∈ C.boundary) = []
    · simp only [detachedCaller, ite_eq_left he] at h; cases h
    · simp only [detachedCaller, ite_eq_right he]

theorem fresh_step {c : FanCaller (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
    (h : (detachedCaller x c e).fresh = true) : detachedCaller x c e =
      freshCaller x e.child (match e.step with | .face _ _ => true | .bridge _ _ => false) := by
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face s runs => rfl
  | bridge s j =>
    by_cases he : c.eligible.filter (· ∈ C.boundary) = []
    · simp only [detachedCaller, ite_eq_left he]
    · simp only [detachedCaller, ite_eq_right he] at h; cases h

/-- Fresh in terms of the step. -/
theorem fresh_iff {c : FanCaller (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} :
    (detachedCaller x c e).fresh = true ↔ (∃ s runs, e.step = .face s runs) ∨ ∀ t ∈ c.eligible, t ∉ e.child.boundary := by
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face s runs => exact ⟨fun _ => .inl ⟨s, runs, rfl⟩, fun _ => rfl⟩
  | bridge s j =>
    have hn : (∀ t ∈ c.eligible, t ∉ C.boundary) ↔ c.eligible.filter (· ∈ C.boundary) = [] := by
      rw [List.filter_eq_nil_iff]; simp
    dsimp only
    rw [hn]
    by_cases he : c.eligible.filter (· ∈ C.boundary) = []
    · exact ⟨fun _ => .inr he, fun _ => by simp only [detachedCaller, ite_eq_left he]; rfl⟩
    · refine ⟨fun h => ?_, ?_⟩
      · simp only [detachedCaller, ite_eq_right he] at h; cases h
      · rintro (⟨s, r, h⟩ | h)
        · cases h
        · exact absurd h he

section
variable {d c q : FanCaller (ST1.representative x.1.1)} {P κ θ ε : ℝ} {K N : ℕ} {w : Plan}
  {e e' : PeelEvent (ST1.representative x.1.1)}

/-- Two fresh children of the same disk are the same caller, so their trees are equal. -/
theorem fresh_tree (hc : Located c.disk) (hq : Located q.disk) (he : e ∈ callerTrace x c) (he' : e' ∈ callerTrace x q)
    (ht : Twin e e') (hf : (detachedCaller x c e).fresh = true) (hf' : (detachedCaller x q e').fresh = true) (r : List ℕ) (b : ℕ)
    (P unit : ℝ) : (descendCaller x (detachedCaller x c e) r).map (fun f => callerNode x f b P unit) =
      (descendCaller x (detachedCaller x q e') r).map (fun f => callerNode x f b P unit) := by
  obtain ⟨t1, t2, t3⟩ := ht
  have hdir : callerDirection x (detachedCaller x c e) = callerDirection x (detachedCaller x q e') := by
    rw [fresh_step hf, fresh_step hf', ← t1]
    cases hs : e.step with
    | bridge s j => rfl
    | face s runs =>
      obtain ⟨z, hz, hza⟩ := caller_event_located hc he
      obtain ⟨z', hz', hzb⟩ := caller_event_located hq he'
      have h1 := P1589.face_direction hz hza hs
      have h2 := P1589.face_direction hz' hzb (t1.symm.trans hs)
      have hd : physicalDirection x e.child.outerFlag = physicalDirection x e'.child.outerFlag := by
        cases h1' : physicalDirection x e.child.outerFlag <;>
          cases h2' : physicalDirection x e'.child.outerFlag <;> simp_all
      simpa only [freshCaller, callerDirection, Bool.true_and] using hd
  have g1 : P1589.Good x (detachedCaller x c e) := ⟨detached_valid he, detached_located hc he⟩
  have g2 : P1589.Good x (detachedCaller x q e') := ⟨detached_valid he', detached_located hq he'⟩
  refine P1589.tree_eq same_marked ?_ g1 g2 r b P unit
  rw [fresh_step hf, fresh_step hf', ← t1] at hdir ⊢
  exact P1589.fresh_rel same_marked t2 (by simpa using t3) _ hdir

/-- A child of c with a new source: its twin has a new source. -/
theorem Twinned.fresh (H : Twinned x d w c q) (A : Aimed x d ε N w)
    (inner : ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt x m = some t → ∀ s ∈ d.disk.boundary, Close x ε d.disk s t → s ∈ d.eligible)
    (ht : Twin e e') (hf : (detachedCaller x c e).fresh = true) : (detachedCaller x q e').fresh = true := by
  rw [fresh_iff] at hf ⊢
  rcases hf with ⟨s, runs, h⟩ | h
  · exact .inl ⟨s, runs, ht.1.symm.trans h⟩
  · refine .inr fun u hu huC => ?_
    obtain ⟨h1, h2⟩ := (H.elig' u).1 hu
    obtain ⟨huD, s, hs, hin⟩ := (A.elig u).1 h1
    obtain ⟨hN, t, -, e1, htD, -, -, -, hclose⟩ := A.spot s hs
    exact h u ((H.elig u).2 ⟨inner _ hN t htD e1 u huD (hclose u hin), h2⟩) (same_boundary ht.2.1 ▸ huC)

/-- A child of c which keeps the labels: the twin keeps its labels too. -/
theorem Twinned.child (H : Twinned x d w c q) (hv : CallerValid d) (A : Aimed x d ε N w) (hK : w.length = K) (T : Tidy x ε N d c)
    (he : e ∈ callerTrace x c) (he' : e' ∈ callerTrace x q) (ht : Twin e e') (hf : (detachedCaller x c e).fresh = false)
    (T' : Tidy x ε N d (detachedCaller x c e)) (hF : Firm x P κ θ K d (detachedCaller x c e)) :
    (detachedCaller x q e').fresh = false ∧ (detachedCaller x c e).positive = false ∧ (detachedCaller x q e').positive = false ∧
      Twinned x d w (detachedCaller x c e) (detachedCaller x q e') := by
  have hB := same_boundary ht.2.1
  have hdisk : (detachedCaller x c e).disk = e.child := P505.detachedCaller_disk _ _ _
  have hdisk' : (detachedCaller x q e').disk = e'.child := P505.detachedCaller_disk _ _ _
  have hform := old_form hf
  have hel : ∀ t ∈ (detachedCaller x c e).eligible, t ∈ c.eligible ∧ t ∈ e.child.boundary := by
    intro t h
    rw [hform] at h
    simpa using List.mem_filter.1 h
  have g1 : P1589.Good x (detachedCaller x c e) := ⟨detached_valid he, detached_located H.good.2 he⟩
  have g2 : P1589.Good x (detachedCaller x q e') := ⟨detached_valid he', detached_located H.good'.2 he'⟩
  have hf' : (detachedCaller x q e').fresh = false := by
    obtain ⟨s, hs, t, t', h1, h2, -, -, h5, h6, h7, -, -, h10, h11⟩ := aim A hK T' hF
      (fun t h => hv.2.1 t ((H.elig t).1 (hel t h).1).1) g1.1.2.1
    have htc := H.good.1.2.1 t (hel t h2).1
    have htD := hv.2.1 t ((H.elig t).1 (hel t h2).1).1
    have h8 : t' ∈ c.disk.boundary := (T _ (A.spot s hs).1 t htD h1 t' h11 h10).2.2 htc
    rw [hdisk] at h7
    by_contra hn
    rw [Bool.not_eq_false, fresh_iff] at hn
    rcases hn with ⟨s, runs, h⟩ | h
    · have : (detachedCaller x c e).fresh = true := fresh_iff.2 (.inl ⟨s, runs, ht.1.trans h⟩)
      rw [hf] at this; cases this
    · exact h t' ((H.elig' t').2 ⟨h6, h8⟩) (hB ▸ h7)
  have hform' := old_form hf'
  obtain ⟨r1, r2⟩ := arc_child H.good.1 H.good.2 H.zero H.rim H.arc he hf
  have hsub : ∀ t ∈ e.child.boundary, t ∈ d.disk.boundary → t ∈ c.disk.boundary := by
    intro t h1 h2
    obtain ⟨b, hb, rfl⟩ := P964.boundary_slot h1
    obtain ⟨b', hb'⟩ := (P1589.event_below he).1 b
    rw [hb'] at h2 ⊢
    exact P964.slot_boundary (H.rim b' h2)
  refine ⟨hf', by rw [hform], by rw [hform'], ⟨?_, ?_, g1, g2, by rw [hform], by rw [hform'], fun j => ?_, fun j => ?_, fun t => ?_,
    fun t => ?_, hdisk ▸ r1, hdisk ▸ r2⟩⟩
  · rw [hdisk, hdisk']; exact ht.2.1
  · rw [hdisk, hdisk']; exact ht.2.2
  · rw [hform]; exact H.lab j
  · rw [hform']; exact H.lab' j
  · rw [hform]
    simp only [List.mem_filter, decide_eq_true_eq, H.elig]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub t h.2 (hv.2.1 t h.1)⟩, h.2⟩⟩
  · rw [hdisk, hform']
    simp only [List.mem_filter, decide_eq_true_eq, H.elig', ← hB]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub t h.2 ((A.elig t).1 h.1).1⟩, h.2⟩⟩

theorem Along.firm : ∀ {r : List ℕ}, Along x P κ θ K d c r → Firm x P κ θ K d c
  | [], h => h
  | _ :: _, h => h.1

theorem tree_some {c1 : FanCaller (ST1.representative x.1.1)} {i : ℕ} (h : (callerChildren x c)[i]? = some c1) {b : List ℕ}
    {f : FanCaller (ST1.representative x.1.1)} (hf : descendCaller x c1 b = some f) (P unit : ℝ) :
    callerTree x c P unit (i :: b) = .inr (callerNode x f (Encodable.encode (i :: b)) P unit) := by
  unfold callerTree
  simp only [descendCaller, h, Option.bind_some, hf]

/-- **The induction.** -/
theorem walk (hP : 1 < P) (hκ : 0 < κ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (hv : CallerValid d) (A : Aimed x d ε N w) (hK : w.length = K)
    (hs : ε * d.disk.filling.1 ≤ θ * κ * P)
    (inner : ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt x m = some t → ∀ s ∈ d.disk.boundary, Close x ε d.disk s t → s ∈ d.eligible)
    (unit : ℝ) : ∀ (r : List ℕ) (c q : FanCaller (ST1.representative x.1.1)), Twinned x d w c q → Along x P κ θ K d c r →
      (∀ b, b <+: r → ∀ c', descendCaller x c b = some c' →
        (∀ b', b' <+: b → ∀ c'', descendCaller x c b' = some c'' → c''.fresh = false) → Tidy x ε N d c') →
      ∃ r', Matched κ θ w (callerTree x c P unit) (callerTree x q P unit) r r' := by
  have hP0 : 0 < P := by linarith
  have hτ := P163.clock_pos hP
  intro r
  induction r with
  | nil => exact fun c q _ _ _ => ⟨[], rfl, 1, le_rfl, rfl, fun n h1 h2 => by simp at h2; omega⟩
  | cons i r ih =>
    intro c q H hA hT
    obtain ⟨hF, s, e, hse, hlen, hi, hA⟩ := hA
    have T : Tidy x ε N d c := hT [] List.nil_prefix c rfl fun b' hb' c'' hc'' => by
      rw [List.prefix_nil.1 hb'] at hc''
      cases hc''; exact hF.old
    obtain ⟨t, t', hc, hq, htc, near⟩ := H.ready hv A hK T hF hs
    have he : e ∈ callerTrace x c := List.mem_of_getElem? hse
    have hθT : 0 < θ * F05.peelingTime P := by positivity
    have hsl : s + 1 ≤ (callerTrace x c).length := (List.getElem?_eq_some_iff.1 hse).1
    obtain ⟨e', he', ht⟩ := twins hc hq H.disks H.blue (Twinned.height (by positivity) hθ' hF hc hq H.disks near hsl fun m hm => by
      have : (m : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.1 hm
      linarith) s (Nat.lt_succ_self s) e hse
    have hmem : detachedCaller x q e' ∈ callerChildren x q := by
      simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
      exact .inl ⟨e', he', rfl⟩
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hmem
    by_cases hf : (detachedCaller x c e).fresh = true
    · -- a new source: the same caller from here on
      rw [ite_eq_left hf] at hA
      obtain ⟨hpos, hsrc, hbig⟩ := hA
      have hf' := H.fresh A inner ht hf
      have key (b : List ℕ) (hb : b <+: r) : ∃ f f', descendCaller x (detachedCaller x c e) b = some f ∧
          descendCaller x (detachedCaller x q e') b = some f' ∧ ∀ m u, callerNode x f m P u = callerNode x f' m P u := by
        have h1 := hκ.trans_le (hbig b hb)
        have h2 := fun m u => fresh_tree H.good.2 H.good'.2 he he' ht hf hf' b m P u
        cases h3 : descendCaller x (detachedCaller x c e) b with
        | none =>
          unfold callerTree at h1
          rw [h3] at h1
          exact absurd h1 (lt_irrefl _)
        | some f =>
          cases h4 : descendCaller x (detachedCaller x q e') b with
          | none => have := h2 0 0; rw [h3, h4] at this; cases this
          | some f' => exact ⟨f, f', rfl, rfl, fun m u => by have := h2 m u; rw [h3, h4] at this; exact Option.some.inj this⟩
      refine ⟨i' :: r, by simp, 1, le_rfl, rfl, fun n h1 h2 => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [List.take_succ_cons]
      obtain ⟨f, f', hff, hff', heq⟩ := key (r.take m) (List.take_prefix _ _)
      refine ⟨_, _, tree_some hi hff P unit, tree_some hi' hff' P unit, fun h => by omega, fun _ => ?_, fun h => ?_, ?_⟩
      · have h3 : (callerNode x f 0 P unit).2 = (callerNode x f' 0 P unit).2 := by rw [heq]
        exact h3
      · obtain rfl : m = 0 := by omega
        cases hff'
        have h3 : (callerNode x f 0 P unit).2.2.2.1 = (callerNode x (detachedCaller x q e') 0 P unit).2.2.2.1 := by rw [heq]
        cases hff
        change κ ≤ (callerNode x (detachedCaller x q e') 0 P unit).2.2.2.1
        rw [← h3]
        show κ ≤ if (detachedCaller x c e).fresh ∧ 0 < (detachedCaller x c e).disk.filling.1 then _ else (0 : ℝ)
        rw [ite_eq_left ⟨hf, hpos⟩]
        exact hsrc
      · have h1 := hbig (r.take m) (List.take_prefix _ _)
        unfold callerTree at h1
        rw [hff] at h1
        dsimp only at h1
        rw [heq] at h1
        exact h1
    · -- the labels go on
      have hf0 : (detachedCaller x c e).fresh = false := by simpa using hf
      rw [ite_eq_right hf] at hA
      have hT' : ∀ b, b <+: r → ∀ c', descendCaller x (detachedCaller x c e) b = some c' →
          (∀ b', b' <+: b → ∀ c'', descendCaller x (detachedCaller x c e) b' = some c'' → c''.fresh = false) → Tidy x ε N d c' := by
        intro b hb c' hc' hold
        refine hT (i :: b) (List.cons_prefix_cons.2 ⟨rfl, hb⟩) c' (by simp only [descendCaller, hi, Option.bind_some, hc']) ?_
        intro b' hb' c'' hc''
        cases b' with
        | nil => cases hc''; exact hF.old
        | cons j b' =>
          obtain ⟨rfl, hb1⟩ := List.cons_prefix_cons.1 hb'
          simp only [descendCaller, hi, Option.bind_some] at hc''
          exact hold b' hb1 c'' hc''
      have hF' := Along.firm hA
      have T' : Tidy x ε N d (detachedCaller x c e) := hT' [] List.nil_prefix _ rfl fun b' hb' c'' hc'' => by
        rw [List.prefix_nil.1 hb'] at hc''
        cases hc''; exact hf0
      obtain ⟨hf', hp, hp', H'⟩ := H.child hv A hK T he he' ht hf0 T' hF'
      obtain ⟨r', hl, R, hR, hdrop, hn⟩ := ih _ _ H' hA hT'
      refine ⟨i' :: r', by simp [hl], R + 1, by omega, by simpa using hdrop, fun n h1 h2 => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [List.take_succ_cons]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨g1, g2⟩ := H'.soft hv A hK T' hF' hs hP hκ hθ hθ' hf' hp hp' (Encodable.encode (i :: r.take 0))
          (Encodable.encode (i' :: r'.take 0)) unit
        exact ⟨_, _, tree_some hi rfl P unit, tree_some hi' rfl P unit, fun _ => g1, fun h => by omega, fun h => by omega, g2⟩
      · obtain ⟨v, v', g1, g2, g3, g4, g5, g6⟩ := hn m hm (by simpa using h2)
        have up {c c1 : FanCaller (ST1.representative x.1.1)} {i : ℕ} (hi : (callerChildren x c)[i]? = some c1) {b : List ℕ} {v}
            (hv : callerTree x c1 P unit b = .inr v) : callerTree x c P unit (i :: b) = .inr (Encodable.encode (i :: b), v.2) := by
          unfold callerTree at hv
          cases h : descendCaller x c1 b with
          | none => rw [h] at hv; cases hv
          | some f =>
            rw [h] at hv
            rw [tree_some hi h, ← Sum.inr.inj hv]
            rfl
        refine ⟨_, _, up hi g1, up hi' g2, fun h => ?_, fun h => g4 (by omega), fun h => g5 (by omega), g6⟩
        have := g3 (by omega)
        exact ⟨this.signs, this.source, this.area, this.perim, this.route, this.labels⟩
end

/-- **MATCHING**, without hypotheses. -/
theorem Matching_of : Matching := by
  intro k x d P unit κ θ ε K N a hP hv hl hκ hθ hθ' hε _ hA hC w hK hw
  have hF := Along.firm hA
  have hstart : (mapAsked x d.disk w).sourceIndex = 0 :=
    P1289.zeroSlot_of_nonpos (show (diskEntryQuery (windowsCode (w.map (·.1)))).1 ≤ 0 by rw [diskEntryQuery_windowsCode]) _
  have hval : CallerValid (mapAsked x d.disk w) := P1557.mapQuery_valid x hv.1 _
  have hrim : P964.Rimmed (x := x) d.disk.boundary d.disk := by
    intro b hb
    obtain ⟨b', h1, h2⟩ := P964.boundary_slot hb
    exact hv.1 (sideNumber_injective h2) ▸ h1
  have H : Twinned x d w d (mapAsked x d.disk w) :=
    ⟨⟨rfl, fun _ => rfl⟩, rfl, ⟨hv, hl⟩, ⟨hval, hl⟩, hF.start, hstart, fun _ => rfl, fun j => poolSlot_eq _ _ j,
      fun t => ⟨fun h => ⟨h, hv.2.1 t h⟩, fun h => h.1⟩, fun t => ⟨fun h => ⟨h, hval.2.1 t h⟩, fun h => h.1⟩, hrim, Arc.refl _⟩
  exact walk hP hκ hθ hθ' hv (aimed hK hC hw) hK hC.small (fun m hm t ht h => (hC.inner m hm t ht h).2.2) unit a d _ H hA hC.apart

end CriticalFK.P1825
