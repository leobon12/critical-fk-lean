import CriticalFK.P1664Rank
import CriticalFK.P910Trace
import CriticalFK.S03Witnesses

/-! P1664: a disk of an actual block is one of finitely many disks named by rules. The list of names
depends only on the code, the marks and the scale. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1664
open I01 S48 P967

variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Names: a request, and the whole disk, the survivor, or a rank. -/
abbrev Name (h i : ℕ) := Fin (mosaicRequests h).length × Option (Option (Fin (i+1)))

def nameAddress (h : ℕ) {i : ℕ} (κ : Name h i) : S12.Address := (mosaicRequests h)[κ.1].address

def reqSpot (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (r : MosaicRequest)
    (o : Option (Option ℕ)) : Spot :=
  match r, o with
  | .terminal a t, some none => .front (frontRule P q m a t)
  | .sweep a t u, some (some r) => .kid (kidRule P q m a t u r)
  | _, _ => .whole

def nameSpot (P : ℝ) (h : ℕ) (m : MosaicMarks) {i : ℕ} (κ : Name h i) : Spot :=
  reqSpot P (mosaicRequests h) m (mosaicRequests h)[κ.1] (κ.2.map fun o => o.map Fin.val)

theorem name_legal (P : ℝ) (h : ℕ) (m : MosaicMarks) {i : ℕ} (κ : Name h i) :
    (nameSpot P h m κ).Legal := by
  unfold nameSpot reqSpot
  split
  · exact front_stops _ _ _ _ _
  · trivial
  · trivial

/-- The disk with the name `κ`. -/
def named (P : ℝ) (h : ℕ) (m : MosaicMarks) {i : ℕ} (κ : Name h i) (x : PalmSample) :=
  palmFound x (sideOf (nameAddress h κ)) (rulesOf (nameAddress h κ)) fun _ => nameSpot P h m κ

theorem word_eq {a : S12.Address} {d} (h : mosaicCaller x a = some d) :
    word x a = callerSteps x.2.1 d := by
  unfold word callerSteps
  rw [P874.requestTrace_eq h]

theorem state_eq {a : S12.Address} {d} (h : mosaicCaller x a = some d) (l : ℕ) :
    mosaicState x a l = P660.stateOf x.2.1 d l := by
  unfold mosaicState P660.stateOf
  rw [h]; rfl

/-- A state after `l` steps exists only if there are `l` steps. -/
theorem state_length {a : S12.Address} {d} (h : mosaicCaller x a = some d) {l : ℕ} {z}
    (hz : mosaicState x a l = some z) : l ≤ (word x a).length := by
  rw [state_eq h] at hz
  unfold P660.stateOf at hz
  split_ifs at hz with h0
  · omega
  · obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hz
    have := (List.getElem?_eq_some_iff.1 he).1
    rw [word_eq h, callerSteps, List.length_map]; omega

/-- A jump named by an admissible terminal is not the one before which it stops. -/
theorem no_before (hr : c.Realized x P m) {j : ℕ} {a : S12.Address} {i : ℕ}
    (hj : (mosaicRequests c.key.requests)[j]? = some (.terminal a (.beforeJump i)))
    (hs : (designatedStep x P (mosaicRequests c.key.requests) m a i).isSome) : False := by
  have hsep := hr.1.2.2.1
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
  set q := mosaicRequests c.key.requests with hq
  have hget : ∀ {k r}, q[k]? = some r → (finiteMosaicPieces x P c.key.requests m)[k]? =
      some (readMosaicPiece x P q m k r) := by
    intro k r hk
    unfold finiteMosaicPieces
    rw [List.getElem?_map, List.getElem?_zipIdx, ← hq, hk]
    simp
  -- the request of the jump
  obtain ⟨r, hr0, hrj, hr1, hr2⟩ : ∃ r, q[i]? = some r ∧ r.address = a ∧
      (∀ b t, r ≠ .terminal b t) ∧ (readMosaicPiece x P q m i r).last = s + 1 ∧
        (∀ b, r ≠ .fresh b) ∧ ∀ t u, r ≠ .central t u := by
    unfold designatedStep at hs
    have hjump : ∀ {f : Bool} {ε : ℚ} {k : ℕ}, (mosaicJumpIndices x a P ε f)[k]? = some s →
        ∃ e, mosaicJump x a P ε f k = some (s,e) := by
      intro f ε k hk
      have h1 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? hk)).1
      refine ⟨(mosaicTrace x a)[s], ?_⟩
      unfold mosaicJump
      rw [hk]
      simp [List.getElem?_eq_getElem h1]
    cases hi : q[i]? with
    | none => rw [hi] at hs; cases hs
    | some r =>
      rw [hi] at hs
      refine ⟨r, rfl, ?_⟩
      cases r <;> dsimp only at hs <;> try cases hs
      all_goals
        split_ifs at hs with hb
        obtain ⟨e, he⟩ := hjump hs
        subst hb
        refine ⟨rfl, by simp, ?_, by simp, by simp⟩
        simp only [readMosaicPiece, MosaicRequest.address, he]
  have h1 := hget hj
  have h2 := hget hr0
  have hstep : (readMosaicPiece x P q m j (.terminal a (.beforeJump i))).first = s := by
    change (designatedStep x P q m a i).getD 0 = s
    rw [hs]; rfl
  have key : (readMosaicPiece x P q m j (.terminal a (.beforeJump i))).Separate
      (readMosaicPiece x P q m i r) → False := by
    intro h
    unfold MosaicPiece.Separate at h
    rw [P873.read_request, P873.read_request] at h
    cases r <;> simp_all
  have key' : (readMosaicPiece x P q m i r).Separate
      (readMosaicPiece x P q m j (.terminal a (.beforeJump i))) → False := by
    intro h
    unfold MosaicPiece.Separate at h
    rw [P873.read_request, P873.read_request] at h
    cases r <;> simp_all
  obtain ⟨hl1, hg1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hl2, hg2⟩ := List.getElem?_eq_some_iff.1 h2
  rcases lt_trichotomy j i with hlt | rfl | hlt
  · exact key (by simpa only [hg1, hg2] using List.pairwise_iff_getElem.1 hsep j i hl1 hl2 hlt)
  · rw [hj] at hr0
    exact hr1 _ _ (Option.some.inj hr0).symm
  · exact key' (by simpa only [hg1, hg2] using List.pairwise_iff_getElem.1 hsep i j hl2 hl1 hlt)

theorem clock_eq {l : ℕ} {w : List F14.Step} (h : l ≤ w.length) : clock l w = some l := by
  unfold clock; exact ite_eq_left h

/-- The rule of an admissible terminal gives its step. -/
theorem front_value (hr : c.Realized x P m) {j : ℕ} {a : S12.Address} {t : MosaicTime}
    (hj : (mosaicRequests c.key.requests)[j]? = some (.terminal a t))
    (hv : ValidTime x P (mosaicRequests c.key.requests) m a t)
    (hl : requestStep x P (mosaicRequests c.key.requests) m a t ≤ (word x a).length) :
    frontRule P (mosaicRequests c.key.requests) m a t (word x a) =
      some (requestStep x P (mosaicRequests c.key.requests) m a t) := by
  rw [requestStep_eq] at hl ⊢
  cases t with
  | mark lo hi k => exact clock_eq hl
  | start => exact clock_eq (Nat.zero_le _)
  | stop => exact absurd rfl hv.2.1
  | beforeJump i => exact (no_before hr hj (hv.2.2 i (.inl rfl))).elim
  | afterJump i =>
    have := hv.2.2 i (.inr rfl)
    rw [designated_eq] at this
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 this
    simp only [frontRule, stepOf, hs, Option.map_some, Option.getD_some]

/-- The disk of an admissible terminal has a name. -/
theorem terminal_named (hr : c.Realized x P m) {j i : ℕ} (hj : j < (mosaicRequests c.key.requests).length)
    {a : S12.Address} {t : MosaicTime} (hq : (mosaicRequests c.key.requests)[j] = .terminal a t)
    {D} (hD : (readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a t)).terminalCell = some D) :
    ∃ κ : Name c.key.requests i, named P c.key.requests m κ x = some D := by
  have hj? : (mosaicRequests c.key.requests)[j]? = some (.terminal a t) := by rw [List.getElem?_eq_getElem hj, hq]
  have hmem : readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a t) ∈ finiteMosaicPieces x P c.key.requests m := by
    unfold finiteMosaicPieces
    exact List.mem_map.2 ⟨(.terminal a t,j), List.mem_zipIdx_iff_getElem?.2 hj?, rfl⟩
  have hv : ValidTime x P (mosaicRequests c.key.requests) m a t := (hr.1.2.1 _ hmem).2.2.2.1
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
  change mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z at hz
  have hc : ∃ d, mosaicCaller x a = some d := by
    cases h : mosaicCaller x a with
    | none => unfold mosaicState at hz; rw [h] at hz; cases hz
    | some d => exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hc
  have hlen := state_length hd hz
  change (if requestStep x P (mosaicRequests c.key.requests) m a t = 0 ∧ ((mosaicCaller x a).map (·.fresh)).getD false = true
    then z.disk else z.pointedDisk) = D at hD
  rw [hd] at hD
  have hadd : ∀ o, nameAddress c.key.requests ((⟨j,hj⟩,o) : Name c.key.requests i) = a := fun o => by
    exact congrArg MosaicRequest.address hq
  rw [state_eq hd] at hz
  by_cases h0 : requestStep x P (mosaicRequests c.key.requests) m a t = 0 ∧ d.fresh = true
  · refine ⟨(⟨j,hj⟩,none), ?_⟩
    unfold named
    rw [hadd, palmFound_eq hd]
    have : nameSpot P c.key.requests m ((⟨j,hj⟩,none) : Name c.key.requests i) = .whole := by
      exact (congrArg (fun r => reqSpot P (mosaicRequests c.key.requests) m r none) hq :)
    rw [this]
    rw [h0.1] at hz
    have h1 : z.disk = d.disk := by rw [← Option.some.inj hz]
    rw [ite_eq_left (by exact h0), h1] at hD
    exact congrArg some hD
  · refine ⟨(⟨j,hj⟩,some none), ?_⟩
    unfold named
    rw [hadd, palmFound_eq hd]
    have : nameSpot P c.key.requests m ((⟨j,hj⟩,some none) : Name c.key.requests i) =
        .front (frontRule P (mosaicRequests c.key.requests) m a t) := by
      exact (congrArg (fun r => reqSpot P (mosaicRequests c.key.requests) m r (some none)) hq :)
    rw [this]
    dsimp only [spotAt]
    rw [← word_eq hd, front_value hr hj? hv hlen, Option.bind_some, ite_eq_right h0, hz]
    rw [ite_eq_right (by exact h0)] at hD
    exact congrArg some hD

end CriticalFK.P1664
