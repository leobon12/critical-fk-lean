import CriticalFK.P2115Place

/-! P2115: marked places of the rim are marked heights of the first frame. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {q : Spot} {v y y' : Bool × ℕ → ℤ}

theorem fallL (hn : D.Rd n) (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) .rim (v z)) (e : ℤ)
    (hw : ∀ᶠ z in D.F, 0 ≤ targetAt (D.Z z).x (n z) - 1 - v z + e * rimLen (D.Z z).x (n z) ∧ targetAt (D.Z z).x (n z) - 1 - v z + e * rimLen (D.Z z).x (n z) < rimLen (D.Z z).x (n z)) :
    D.HP n .left (fun _ => 0) fun z => targetAt (D.Z z).x (n z) - 1 - v z + e * rimLen (D.Z z).x (n z) := by
  refine .inr ⟨.start, .fall .left q, 0, _, rfl, start_tick, ?_, .of_forall fun _ => (add_zero _).symm⟩
  filter_upwards [hn.2, h, hw] with z h1 h2 ⟨h3, h4⟩
  refine ⟨?_, h3, .inl rfl⟩
  have := P2069.Reads.fall_left h1 h2
  rwa [← Int.add_mul_emod_self_right (targetAt (D.Z z).x (n z) - 1 - v z) e, Int.emod_eq_of_lt h3 h4] at this

theorem fallR (hn : D.Rd n) (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) .rim (v z)) (e : ℤ)
    (hw : ∀ᶠ z in D.F, 0 ≤ v z - targetAt (D.Z z).x (n z) - 1 + e * rimLen (D.Z z).x (n z) ∧ v z - targetAt (D.Z z).x (n z) - 1 + e * rimLen (D.Z z).x (n z) < rimLen (D.Z z).x (n z)) :
    D.HP n .right (fun _ => 0) fun z => v z - targetAt (D.Z z).x (n z) - 1 + e * rimLen (D.Z z).x (n z) := by
  refine .inr ⟨.start, .fall .right q, 0, _, rfl, start_tick, ?_, .of_forall fun _ => (add_zero _).symm⟩
  filter_upwards [hn.2, h, hw] with z h1 h2 ⟨h3, h4⟩
  refine ⟨?_, h3, .inl rfl⟩
  have := P2069.Reads.fall_right h1 h2
  rwa [← Int.add_mul_emod_self_right (v z - targetAt (D.Z z).x (n z) - 1) e, Int.emod_eq_of_lt h3 h4] at this

/-- A bounded difference of two places of a rim is a number. -/
theorem rp_near (hn : D.Cal n) (H : D.RP n y) (H' : D.RP n y') {B : ℤ} (hB : ∀ᶠ z in D.F, |y z - y' z| ≤ B) : ∃ d, ∀ᶠ z in D.F, y z = y' z + d := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  obtain ⟨q, c, v, h1, h2⟩ := H
  obtain ⟨q', c', v', h3, h4⟩ := H'
  obtain ⟨d, hd⟩ := bdd h1 h3 (B := B + |c| + |c'|) (by
    filter_upwards [hB, h2, h4] with z a1 a2 a3
    rw [abs_le] at a1 ⊢
    have := neg_abs_le c; have := le_abs_self c; have := neg_abs_le c'; have := le_abs_self c'
    constructor <;> omega)
  exact ⟨d + c - c', (hd.and (h2.and h4)).mono fun z h => by rw [h.2.1, h.2.2, h.1]; ring⟩

theorem tgt_near (hn : D.Rd n) (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) .rim (v z)) {B : ℤ} (hB : ∀ᶠ z in D.F, |v z - targetAt (D.Z z).x (n z)| ≤ B) :
    ∃ d, ∀ᶠ z in D.F, v z = targetAt (D.Z z).x (n z) + d := rp_near hn.1 (rp_of h) (rp_tgt hn) hB

theorem hp_left (hn : D.Rd n) (H : D.RP n y) (hy : ∀ᶠ z in D.F, 0 ≤ y z ∧ y z < targetAt (D.Z z).x (n z)) :
    D.HP n .left (fun _ => 0) fun z => targetAt (D.Z z).x (n z) - 1 - y z := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  rcases rp_lt hn.1 (rp_of h1) (rp_tgt hn) with h | h
  · refine hp_congr (hp_add (fallL hn h1 0 ?_) (-c)) (h2.mono fun z h => by rw [h]; ring)
    filter_upwards [h, hy, h2, rim_big hn.1 (|c| + 1)] with z a1 a2 a3 a4
    have := le_abs_self c; constructor <;> omega
  · obtain ⟨d, hd⟩ := tgt_near hn h1 (B := |c|) (by
      filter_upwards [h, hy, h2] with z a1 a2 a3
      rw [abs_le]; have := neg_abs_le c; have := abs_nonneg c; constructor <;> omega)
    exact .inl ⟨-1 - d - c, (hd.and h2).mono fun z h => by dsimp only; rw [h.2, h.1]; ring⟩

theorem hp_left' (hn : D.Rd n) (H : D.RP n y) (hy : ∀ᶠ z in D.F, targetAt (D.Z z).x (n z) < y z ∧ y z < rimLen (D.Z z).x (n z)) :
    D.HP n .left (fun _ => 0) fun z => rimLen (D.Z z).x (n z) + targetAt (D.Z z).x (n z) - 1 - y z := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  rcases rp_lt hn.1 (rp_of h1) (rp_tgt hn) with h | h
  · obtain ⟨d, hd⟩ := tgt_near hn h1 (B := |c|) (by
      filter_upwards [h, hy, h2] with z a1 a2 a3
      rw [abs_le]; have := le_abs_self c; have := abs_nonneg c; constructor <;> omega)
    refine hp_congr (hp_add (fallL hn (hn.2.mono fun _ h => .target h) 1 ?_) (-d - c)) ((hd.and h2).mono fun z h => by rw [h.2, h.1]; ring)
    filter_upwards [rim_big hn.1 1] with z a; constructor <;> omega
  · refine hp_congr (hp_add (fallL hn h1 1 ?_) (-c)) (h2.mono fun z h => by rw [h]; ring)
    filter_upwards [h, hy, h2, rim_big hn.1 (|c| + 1)] with z a1 a2 a3 a4
    have := neg_abs_le c; constructor <;> omega

theorem hp_right (hn : D.Rd n) (H : D.RP n y) (hy : ∀ᶠ z in D.F, targetAt (D.Z z).x (n z) < y z ∧ y z ≤ rimLen (D.Z z).x (n z)) :
    D.HP n .right (fun _ => 0) fun z => y z - targetAt (D.Z z).x (n z) - 1 := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  rcases rp_lt hn.1 (rp_tgt hn) (rp_of h1) with h | h
  · refine hp_congr (hp_add (fallR hn h1 0 ?_) c) (h2.mono fun z h => by rw [h]; ring)
    filter_upwards [h, hy, h2, rim_big hn.1 (|c| + 1)] with z a1 a2 a3 a4
    have := neg_abs_le c; constructor <;> omega
  · obtain ⟨d, hd⟩ := tgt_near hn h1 (B := |c|) (by
      filter_upwards [h, hy, h2] with z a1 a2 a3
      rw [abs_le]; have := le_abs_self c; have := abs_nonneg c; constructor <;> omega)
    exact .inl ⟨d + c - 1, (hd.and h2).mono fun z h => by dsimp only; rw [h.2, h.1]; ring⟩

theorem hp_right' (hn : D.Rd n) (H : D.RP n y) (hy : ∀ᶠ z in D.F, 0 ≤ y z ∧ y z < targetAt (D.Z z).x (n z)) :
    D.HP n .right (fun _ => 0) fun z => rimLen (D.Z z).x (n z) + y z - targetAt (D.Z z).x (n z) - 1 := by
  obtain ⟨q, c, v, h1, h2⟩ := H
  rcases rp_lt hn.1 (rp_tgt hn) (rp_of h1) with h | h
  · obtain ⟨d, hd⟩ := tgt_near hn h1 (B := |c|) (by
      filter_upwards [h, hy, h2] with z a1 a2 a3
      rw [abs_le]; have := neg_abs_le c; have := abs_nonneg c; constructor <;> omega)
    refine hp_congr (hp_add (fallR hn (hn.2.mono fun _ h => .target h) 1 ?_) (d + c)) ((hd.and h2).mono fun z h => by rw [h.2, h.1]; ring)
    filter_upwards [rim_big hn.1 1] with z a; constructor <;> omega
  · refine hp_congr (hp_add (fallR hn h1 1 ?_) c) (h2.mono fun z h => by rw [h]; ring)
    filter_upwards [h, hy, h2, rim_big hn.1 (|c| + 1)] with z a1 a2 a3 a4
    have := le_abs_self c; constructor <;> omega

end CriticalFK.P2115.Duo
