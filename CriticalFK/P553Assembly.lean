import CriticalFK.P553First

/-! P553: the algebraic assembly, with exactly the named upstream inputs. -/
namespace CriticalFK.P553

theorem L7_11_split_of (h : I01.U7_11a) : I01.L7_11_split :=
  I01.L7_11_split_of h

theorem L7_11_columns_of (h : I01.U7_11a) (h' : I01.U7_11b) : I01.L7_11_columns :=
  I01.L7_11_columns_of (I01.L7_11_split_of h) h'

theorem L7_11_fibers_of (h : I01.L7_11_split) : I01.L7_11_fibers :=
  I01.L7_11_fibers_of h U7_11a_first_of

theorem L7_11_of (h : I01.L7_11_split) (h' : I01.L7_11_columns)
    (h'' : I01.L7_11_fibers) : I01.L7_11 :=
  I01.L7_11_of h h' h''

theorem L7_12_bounded_of (h : I01.U7_11a) (h' : I01.U7_11b) (h'' : I01.U7_12a) :
    I01.L7_12_bounded :=
  I01.L7_12_bounded_of h h' h''

theorem L7_12_of (h : I01.L7_12_bounded) : I01.L7_12 :=
  I01.L7_12_of h

#print axioms L7_11_split_of
#print axioms L7_11_columns_of
#print axioms L7_11_fibers_of
#print axioms L7_11_of
#print axioms L7_12_bounded_of
#print axioms L7_12_of

end CriticalFK.P553
