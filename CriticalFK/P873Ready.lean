import CriticalFK.P873Steps

/-! P873: the requests of the explicit schedule in numbers (`Slot`, `Ready`), and their order. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (Cut CutsGood InteriorSeeds StepChart)

/-- What the requests of the schedule are, in numbers. -/
inductive Slot (g : ℕ → ℕ → ℕ) (x : PalmSample) (P : ℝ) (n a : S12.Address) (κ : ℚ) (D : ℕ) (cuts : List Cut)
    (u : Seeds) (b e : ℕ → ℕ) (i : ℕ) (r : MosaicRequest) : Prop
  | sweep (m : ℕ) (t v : MosaicTime) (hi : i = off D cuts m) (hm : m < cuts.length)
      (hr : r = .sweep n t v)
      (ht : ValidTime x P (keyedBlock g n κ D cuts).q (u, (keyedBlock g n κ D cuts).l) n t)
      (hv : ValidTime x P (keyedBlock g n κ D cuts).q (u, (keyedBlock g n κ D cuts).l) n v)
      (h1 : ((keyedBlock g n κ D cuts).piece x P u i r).first = e m)
      (h2 : ((keyedBlock g n κ D cuts).piece x P u i r).last = b (m + 1))
  | jump (m : ℕ) (f : Bool) (ρ j : ℕ) (hi : i = off D cuts m + 1 + j)
      (hm : cuts[m]? = some (.jump f ρ)) (hr : (jumpAt (g (m + 1)) n κ D f)[j]? = some r)
      (hL : (keyedBlock g n κ D cuts).l[i]? = some ρ)
  | terminal (t : MosaicTime) (hi : i = off D cuts cuts.length) (h0 : cuts = [] → t = .start)
      (hr : r = .terminal n t)
      (ht : ValidTime x P (keyedBlock g n κ D cuts).q (u, (keyedBlock g n κ D cuts).l) n t)
      (h1 : ((keyedBlock g n κ D cuts).piece x P u i r).first = e cuts.length)

theorem off_jump {D : ℕ} {cuts : List Cut} {n κ m f ρ j r} {θ : ℕ → ℕ} (hm : cuts[m]? = some (.jump f ρ))
    (hr : (jumpAt θ n κ D f)[j]? = some r) :
    off D cuts m + 1 + j < off D cuts (m + 1) := by
  have h := (List.getElem?_eq_some_iff.mp hr).1
  rw [jumpAt_length] at h
  rw [off_succ hm, cutSize]
  omega

theorem off_lt {D : ℕ} {cuts : List Cut} {m : ℕ} (hm : m < cuts.length) :
    off D cuts m + 1 ≤ off D cuts (m + 1) := by
  rw [off_succ (List.getElem?_eq_getElem hm)]
  cases cuts[m] <;> simp [cutSize]

theorem kid_label {κ' : ℚ} {cuts : List Cut} {l : ℕ} (hl : l ∈ kidLabels κ' cuts) :
    ∃ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) ∧ l = Encodable.encode (f, κ', r) := by
  obtain ⟨e, he, hel⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
  cases e with
  | time lo hi => simp [cutLabel] at hel
  | jump f r => exact ⟨m, f, r, hm, (Option.some.inj hel).symm⟩

/-- Every step in `jumpIndices … f` has the kind `f` and is large. -/
theorem jumpIndices_kind {x : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {f : Bool} {r l : ℕ} {ev}
    (h : (jumpIndices x a P κ f)[r]? = some l) (he : (requestTrace x a)[l]? = some ev) :
    (κ : ℝ) * P < stepSize ev.step ∧
      ((f = true ∧ ∃ side runs, ev.step = .face side runs) ∨
        (f = false ∧ ∃ side k, ev.step = .bridge side k)) := by
  have h1 := (List.mem_filter.mp (List.mem_of_getElem? h)).2
  rw [he] at h1
  cases hs : ev.step with
  | bridge side k => cases f <;> simp_all [stepSize]
  | face side runs => cases f <;> simp_all [stepSize]

/-- The numbers of the cuts at one sample, and what the requests of the schedule are. -/
structure Ready (g : ℕ → ℕ → ℕ) (x : PalmSample) (P : ℝ) (n a : S12.Address) (κ κ' : ℚ) (D : ℕ) (cuts : List Cut)
    (u : Seeds) (b e : ℕ → ℕ) (c : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  hP0 : 0 < P
  hn : mosaicCaller x n = some c
  hs : mosaicTrace x n = requestTrace x a
  hκ : 0 < κ
  hκ' : 0 < κ'
  hD : 0 < D
  hu : InteriorSeeds u
  h0 : e 0 = 0
  hend : e cuts.length < (requestTrace x a).length
  hlt : ∀ m, m < cuts.length → e m < b (m + 1)
  hbe : ∀ m, m < cuts.length → b (m + 1) ≤ e (m + 1)
  hmono : ∀ k l, k ≤ l → l ≤ cuts.length → e k ≤ e l
  hc : ∀ (m : ℕ) (c : Cut), cuts[m]? = some c → c.steps x a P κ (pull (g 0) u) m = some (b (m + 1), e (m + 1))
  hjump : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) →
    ∃ ev, (jumpIndices x a P κ f)[r]? = some (b (m + 1)) ∧
      (requestTrace x a)[b (m + 1)]? = some ev ∧ 0 < ev.child.filling.1 ∧ e (m + 1) = b (m + 1) + 1
  hsame : ∀ f, jumpIndices x a (palmBlue x) κ' f = jumpIndices x a P κ f
  hbig : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs → κ * P < stepSize e.step →
    8 * D ≤ runs.length
  hat : ∀ (i : ℕ) (r : MosaicRequest), (keyedBlock g n κ D cuts).q[i]? = some r →
    Slot g x P n a κ D cuts u b e i r

/-- The step of the jump with a given label. -/
def labelStep (x : PalmSample) (P : ℝ) (a : S12.Address) (κ : ℚ) (l : ℕ) : ℕ :=
  match Encodable.decode (α := Bool × ℚ × ℕ) l with
  | some (f, _, r) => ((jumpIndices x a P κ f)[r]?).getD 0
  | none => 0

section
variable {g : ℕ → ℕ → ℕ} {x : PalmSample} {P : ℝ} {n a : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut}
  {u : Seeds} {b e : ℕ → ℕ} {c : FanCaller (ST1.representative x.2.1.1.1)}
  (R : Ready g x P n a κ κ' D cuts u b e c)
include R

theorem Ready.exS : ∀ m, m < cuts.length → ∃ t v, (keyedBlock g n κ D cuts).q[off D cuts m]? = some (.sweep n t v) ∧
      ((keyedBlock g n κ D cuts).piece x P u (off D cuts m) (.sweep n t v)).first = e m ∧
      ((keyedBlock g n κ D cuts).piece x P u (off D cuts m) (.sweep n t v)).last = b (m + 1) := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hBl : B.q.length = off D cuts cuts.length + 1 := schedule_length cuts _ _ _
  intro m hm
  have o1 := off_lt (D := D) hm
  have o2 := oM (m + 1) cuts.length hm
  obtain ⟨r, hr⟩ : ∃ r, B.q[off D cuts m]? = some r :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  cases hat _ r hr with
  | sweep m' t v hi hm' hr' _ _ h1 h2 =>
    subst hr'
    have : m = m' := by
      have o3 := off_lt (D := D) hm'
      rcases lt_trichotomy m m' with h | h | h
      · have := oM (m + 1) m' h; omega
      · exact h
      · have := oM (m' + 1) m h; omega
    subst this
    exact ⟨t, v, hr, h1, h2⟩
  | jump m' f ρ j hi hm' hr' _ =>
    have o3 := off_jump hm' hr'
    rcases Nat.lt_or_ge m' m with h | h
    · have := oM (m' + 1) m h; omega
    · have := oM m m' h; omega
  | terminal t hi => omega

theorem Ready.exJ : ∀ (m : ℕ) (f : Bool) (ρ j : ℕ), cuts[m]? = some (.jump f ρ) →
      j < (if f then D else 1) → ∃ r, (keyedBlock g n κ D cuts).q[off D cuts m + 1 + j]? = some r ∧
        (jumpAt (g (m + 1)) n κ D f)[j]? = some r ∧ (keyedBlock g n κ D cuts).l[off D cuts m + 1 + j]? = some ρ := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hBl : B.q.length = off D cuts cuts.length + 1 := schedule_length cuts _ _ _
  intro m f ρ j hm hj
  have hjr := List.getElem?_eq_getElem (show j < (jumpAt (g (m + 1)) n κ D f).length by
    rw [jumpAt_length]; exact hj)
  have o1 := off_jump hm hjr
  have o2 := oM (m + 1) cuts.length (hmN hm)
  obtain ⟨r, hr⟩ : ∃ r, B.q[off D cuts m + 1 + j]? = some r :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  cases hat _ r hr with
  | sweep m' t v hi hm' hr' _ _ h1 h2 =>
    have o3 := off_lt (D := D) hm'
    rcases Nat.lt_or_ge m m' with h | h
    · have := oM (m + 1) m' h; omega
    · have := oM m' m h; omega
  | jump m' f' ρ' j' hi hm' hr' hL =>
    have o3 := off_jump hm' hr'
    have : m = m' := by
      rcases lt_trichotomy m m' with h | h | h
      · have := oM (m + 1) m' h; omega
      · exact h
      · have := oM (m' + 1) m h; omega
    subst this
    cases hm.symm.trans hm'
    obtain rfl : j = j' := by omega
    exact ⟨r, hr, hr', hL⟩
  | terminal t hi => omega

theorem Ready.order : ∀ (i i' : ℕ) (r r' : MosaicRequest), (keyedBlock g n κ D cuts).q[i]? = some r → (keyedBlock g n κ D cuts).q[i']? = some r' → i < i' →
      (((keyedBlock g n κ D cuts).piece x P u i r).last ≤ ((keyedBlock g n κ D cuts).piece x P u i' r').first ∨
        (r.isJump = true ∧ r'.isJump = true ∧ ((keyedBlock g n κ D cuts).piece x P u i r).first = ((keyedBlock g n κ D cuts).piece x P u i' r').first ∧
          ((keyedBlock g n κ D cuts).piece x P u i r).outerStop ≤ ((keyedBlock g n κ D cuts).piece x P u i' r').outerStart)) ∧
      ∀ m t, r ≠ .terminal m t := by
  obtain ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩ := R
  set B := keyedBlock g n κ D cuts with hB
  have hmN : ∀ {m f ρ}, cuts[m]? = some (Cut.jump f ρ) → m < cuts.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  have oM := fun k l (h : k ≤ l) => off_mono (D := D) cuts h
  have hBl : B.q.length = off D cuts cuts.length + 1 := schedule_length cuts _ _ _
  have hlen : ∀ m, m < cuts.length → e (m + 1) ≤ e cuts.length := fun m hm =>
    hmono _ _ hm le_rfl
  intro i i' r r' hr hr' hii
  cases hat i r hr with
  | sweep m t v hi hm hrq _ _ h1 h2 =>
    refine ⟨Or.inl ?_, by rintro m' t' rfl; cases hrq⟩
    have o1 := off_lt (D := D) hm
    rw [h2]
    cases hat i' r' hr' with
    | sweep m' t' v' hi' hm' _ _ _ h1' _ =>
      rw [h1']
      rcases Nat.lt_or_ge m m' with h | h
      · exact (hbe m hm).trans (hmono _ _ h hm'.le)
      · have := oM m' m h; omega
    | jump m' f ρ j hi' hm' hrj hL =>
      obtain ⟨ev, q1, q2, -, -⟩ := hjump m' f ρ hm'
      rw [(jump_read hs hL hrj q1 q2).1]
      have o3 := off_jump hm' hrj
      rcases lt_trichotomy m m' with h | h | h
      · exact ((hbe m hm).trans (hmono _ _ h (hmN hm').le)).trans (hlt m' (hmN hm')).le
      · rw [h]
      · have := oM (m' + 1) m h; omega
    | terminal t' hi' _ _ _ h1' => rw [h1']; exact (hbe m hm).trans (hlen m hm)
  | jump m f ρ j hi hm hrj hL =>
    obtain ⟨ev, q1, q2, -, q4⟩ := hjump m f ρ hm
    obtain ⟨p1, p2, -, -, -, p6⟩ := jump_read (b := B) (u := u) hs hL hrj q1 q2
    have o1 := off_jump hm hrj
    refine ⟨?_, by rcases p6 with ⟨-, -, rfl⟩ | ⟨-, -, rfl, -⟩ <;> simp⟩
    rw [p2, ← q4]
    cases hat i' r' hr' with
    | sweep m' t' v' hi' hm' _ _ _ h1' _ =>
      rw [h1']
      rcases Nat.lt_or_ge m m' with h | h
      · exact Or.inl (hmono _ _ h hm'.le)
      · have := oM m' m h; omega
    | jump m' f' ρ' j' hi' hm' hrj' hL' =>
      obtain ⟨ev', q1', q2', -, -⟩ := hjump m' f' ρ' hm'
      obtain ⟨p1', -, -, -, -, p6'⟩ := jump_read (b := B) (u := u) hs hL' hrj' q1' q2'
      have o3 := off_jump hm' hrj'
      rcases lt_trichotomy m m' with h | h | h
      · rw [p1']
        exact Or.inl ((hmono _ _ h (hmN hm').le).trans (hlt m' (hmN hm')).le)
      · subst h
        cases hm.symm.trans hm'
        cases q2.symm.trans q2'
        rcases p6 with ⟨hf0, rfl, -⟩ | ⟨hf, hjD, rfl, p6⟩
        · rcases p6' with ⟨-, rfl, -⟩ | ⟨hf', -⟩
          · omega
          · rw [hf'] at hf0; cases hf0
        · rcases p6' with ⟨hf', -⟩ | ⟨-, hjD', rfl, p6'⟩
          · rw [hf'] at hf; cases hf
          · right
            refine ⟨rfl, rfl, p1.trans p1'.symm, ?_⟩
            obtain ⟨hbg, hk⟩ := jumpIndices_kind q1 q2
            rcases hk with ⟨-, side, runs, hst⟩ | ⟨hf', -⟩
            · rw [(p6 side runs hst).2, (p6' side runs hst).1]
              exact ringCut_mono hD (u := pull (g (m + 1)) u) (fun _ => hu _) _ (hbig ev (List.mem_of_getElem? q2) side runs hst hbg)
                (by omega) hjD'.le
            · rw [hf'] at hf; cases hf
      · have := oM (m' + 1) m h; omega
    | terminal t' hi' _ _ _ h1' => rw [h1']; exact Or.inl (hlen m (hmN hm))
  | terminal t hi =>
    have := (List.getElem?_eq_some_iff.mp hr').1
    omega

theorem Ready.sep : ∀ (i i' : ℕ) (r r' : MosaicRequest), (keyedBlock g n κ D cuts).q[i]? = some r → (keyedBlock g n κ D cuts).q[i']? = some r' → i < i' →
      ((keyedBlock g n κ D cuts).piece x P u i r).Separate ((keyedBlock g n κ D cuts).piece x P u i' r') := by
  have order := R.order
  have hreq : ∀ i r, ((keyedBlock g n κ D cuts).piece x P u i r).request = r := fun i r => read_request ..
  have hnamed := keyed_named g n κ D cuts
  intro i i' r r' hr hr' hii
  obtain ⟨h1, h2⟩ := order i i' r r' hr hr' hii
  refine separate_of_order (by simpa only [hreq] using h1) (by simpa only [hreq] using h2) ?_
  rw [hreq]
  exact (hnamed.2 r (List.mem_of_getElem? hr)).2

end

end CriticalFK.P873
