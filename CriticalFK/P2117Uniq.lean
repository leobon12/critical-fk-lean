import CriticalFK.P2117Ports

/-! P2117: a slice creates every label once: the numbers in an interface determine the labels and conversely (`uniq_num`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 S08 P965 P873 P1514 P1649 P1995 P2116
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)
open P2115 (Settles World Ctx nested Duo)
open P2115.Duo
open P1989 (rim_inj rim_val)

variable {D : Duo} {i : ℕ} {r : MosaicRequest}

/-- Numbers and labels determine each other. -/
def Once (S : Stage) (i k : ℕ) : Prop := ∀ v v' d d', Num S i k v d → Num S i k v' d' → (v = v' ↔ d = d')

/-- An arc of a rim, read forwards. -/
theorem once_straight {S : Stage} {k : ℕ} {x : PalmSample} {n : S12.Address} {lo hi : ℤ} (h : ∀ v d, Num S i k v d ↔ ∃ p : ℕ, Rim x n p v ∧ lo ≤ p ∧ (p : ℤ) < hi ∧ d = p - lo) : Once S i k := by
  intro v v' d d' h1 h2
  obtain ⟨p, a1, _, _, rfl⟩ := (h _ _).1 h1
  obtain ⟨p', b1, _, _, rfl⟩ := (h _ _).1 h2
  constructor
  · rintro rfl; rw [rim_inj a1 b1]
  · intro e
    obtain rfl : p = p' := by omega
    exact rim_val a1 b1

/-- An arc of a rim, read backwards. -/
theorem once_turned {S : Stage} {k : ℕ} {x : PalmSample} {n : S12.Address} {R lo hi : ℤ} (_ : hi ≤ R) (h : ∀ v d, Num S i k v d ↔ ∃ p : ℕ, Rim x n p v ∧ ((1 ≤ p ∧ R - hi < p ∧ (p : ℤ) ≤ R - lo ∧ d = R - lo - p) ∨ (p = 0 ∧ lo = 0 ∧ 0 < hi ∧ d = 0)))
    (hR : ∀ p v, Rim x n p v → (p : ℤ) < R) : Once S i k := by
  intro v v' d d' h1 h2
  obtain ⟨p, a1, a2⟩ := (h _ _).1 h1
  obtain ⟨p', b1, b2⟩ := (h _ _).1 h2
  have h3 := hR _ _ a1
  have h4 := hR _ _ b1
  constructor
  · rintro rfl
    obtain rfl := rim_inj a1 b1
    rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> omega
  · intro e
    obtain rfl : p = p' := by rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> omega
    exact rim_val a1 b1

theorem once_nil {S : Stage} {k : ℕ} (h : made S i k = []) : Once S i k := fun v v' d d' ⟨_, _, h1⟩ => by rw [h] at h1; cases h1

theorem rim_lt {x : PalmSample} {n : S12.Address} (p v : ℕ) (h : Rim x n p v) : (p : ℤ) < rimLen x n := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := (List.getElem?_eq_some_iff.1 h).1
  have h2 : rimLen x n = c.disk.boundary.length := by simp [rimLen, hc]
  rw [h2]; exact_mod_cast h1

/-- **Every label is created once.** -/
theorem once_slice (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hc : r.isChunk = true) (k : ℕ) : ∀ᶠ z in D.F, Once (D.Z z) i k := by
  by_cases hR : isRing r = true
  · have hj := (P865.ring_jump hR).1
    have H := jmp_of hr hj
    have hn := cal_of hr
    rcases jump_kind hn H hr with ⟨-, σ, hσ⟩ | ⟨h, -⟩
    swap
    · rw [hR] at h; cases h
    have R := ring_ev hr hR rfl hn H hσ
    rcases k with _ | k
    · filter_upwards [R, alive hn] with z ⟨_, _, y, e, runs, _, _, _, _, ⟨_, _, _, a3, _⟩, _⟩ hA v v' d d' h1 h2
      obtain ⟨q, _, b1, b2⟩ := (a3 _ _).1 h1
      obtain ⟨q', _, c1, c2⟩ := (a3 _ _).1 h2
      constructor
      · rintro rfl
        obtain rfl := b1.uniq hA c1
        split_ifs at b2 c2 <;> omega
      · intro e
        obtain rfl : q = q' := by split_ifs at b2 c2 <;> omega
        exact b1.val c1
    · obtain ⟨s, hs, hb⟩ := kid_at hn H
      filter_upwards [R, born_ev hn hs H hb] with z ⟨_, _, y, e, runs, a0, _, _, _, _, a1⟩ ⟨y', e', b0, b1, _⟩
      obtain ⟨rfl, rfl⟩ := ev_uniq a0 b0
      obtain ⟨_, _, c3, c4, c5⟩ := a1 _ b1
      rcases k with _ | k
      · exact once_turned c3 c4 rim_lt
      · exact once_nil (c5 k)
  · cases r with
    | central a b =>
      refine of_top fun b' => ?_
      obtain ⟨r', hr', -, -, -, h4, -, h6, -⟩ := req_at hr b'
      obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, r' = .central a₁ b₁ := by
        cases r' <;> first | exact ⟨_, _, rfl⟩ | (simp [isRing] at h4; done) | (simp [MosaicRequest.isChunk] at h6; done)
      filter_upwards [P1648.central_ev (D.E b').seen hr', P1645.palm_blue (D.E b').seen.set.ready, (D.E b').adm] with j ⟨pair, c, c', q1, q2, q3, _, q4, q5, _⟩ ⟨q6, q7, q8⟩ hA
      obtain ⟨_, c2, c3, c4, c5⟩ := central_fin (S := D.Z (b',j)) hA hr' q1 q2 q3 q4 q5 q6 q7 q8
      rcases k with _ | _ | k
      · exact once_straight c3
      · exact once_turned (by exact_mod_cast c2) c4 rim_lt
      · exact once_nil (c5 k)
    | face => exact absurd rfl hR
    | chunk => exact absurd rfl hR
    | _ => cases hc

/-- The same for the lists. -/
theorem uniq_num (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hc : r.isChunk = true) (k : ℕ) : ∀ᶠ z in D.world.F, ∀ v v' d d', (v, d) ∈ port D i true k z → (v', d') ∈ port D i true k z → (v = v' ↔ d = d') := by
  have := once_slice hr hc k
  change ∀ᶠ z in D.F, _
  filter_upwards [this] with z h v v' d d' h1 h2
  rw [h v v' d d' ⟨d, rfl, h1⟩ ⟨d', rfl, h2⟩]; exact_mod_cast Iff.rfl

end CriticalFK.P2117
#print axioms CriticalFK.P2117.uniq_num
