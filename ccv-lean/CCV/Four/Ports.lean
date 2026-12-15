import CCV.Four.Wire

namespace CCV.Four

open CCV.Model

variable {n : Nat} {x y : Rat} {i j : Fin n} {u : Wire n}

def bitFork (p q : Bool) (x y : Rat) : Rat × Rat :=
  match p, q with
  | true, true => (x + y, x * y / (x + y))
  | false, false => (x * y / (x + y), x + y)
  | true, false => (y, x)
  | false, true => (x, y)

theorem bit_conserved (p q : Bool) (hx : 0 < x) (hy : 0 < y) :
    Conserved [x,y] [(bitFork p q x y).1, (bitFork p q x y).2] := by
  have h := Conserved.parallel hx hy
  have k := Conserved.refl h.input_pos
  cases p <;> cases q
  · exact h.perm (.refl _) (.swap ..)
  · exact k
  · exact k.perm (.refl _) (.swap ..)
  · exact h

theorem bit_growth (hx : 0 < x) (hy : 0 < y) : Growth [x,y] [x+1,y+1] :=
  (Growth.scalar hx (by decide : (0 : Rat) ≤ 1) (by decide)).append
    (Growth.scalar hy (by decide : (0 : Rat) ≤ 1) (by decide))

theorem Conserved.to_bits {xs : List Rat} (h : Conserved xs [x,y]) :
    Capacity.Replacement xs [x+1,y+1] := by
  have hl := h.products.length
  change 2 = xs.length at hl
  exact h.replacement (bit_growth (h.output_pos _ (.head _)) (h.output_pos _ (.tail _ (.head _))))
    (by omega) (by omega)

theorem bit_replacement (p q : Bool) (hx : 0 < x) (hy : 0 < y) :
    Capacity.Replacement [x,y] [(bitFork p q x y).1 + 1, (bitFork p q x y).2 + 1] :=
  (bit_conserved p q hx hy).to_bits

theorem flip_replacement (hx : 0 < x) : Capacity.Replacement [x] [x + 1] := by
  have h : Conserved [x] [x] := .refl (List.forall_mem_singleton.mpr hx)
  exact h.replacement (.scalar hx (by decide) (by decide)) (by simp) (by simp)

namespace Wire

def pack (i j : Fin n) (p q : Bool) (x y : Rat) : Wire n :=
  match p, q with
  | true, true => ⟨.full (plus (spike i y) (spike j x)), .empty⟩
  | false, false => ⟨.empty, .full (plus (spike i x) (spike j y))⟩
  | true, false => ⟨.atom i x, .atom i y⟩
  | false, true => ⟨.atom j y, .atom j x⟩

theorem pack_tag (hij : i ≠ j) (p q : Bool) (x y : Rat) :
    (pack i j p q x y).tag = Plane.pack i j p q := by
  cases p <;> cases q <;> simp [tag, pack, Dir.tag, Plane.pack, Plane.join, hij]

theorem pack_spec (hn : 3 ≤ n) (hij : i ≠ j) (p q : Bool) (hx : 0 < x) (hy : 0 < y) :
    (pack i j p q x y).Valid ∧ Conserved [x,y] (pack i j p q x y).losses := by
  have h := Conserved.parallel hx hy
  have k := Conserved.refl h.input_pos
  cases p <;> cases q
  · obtain ⟨hw, ha, hb⟩ := packed_slots hn hij hx hy
    refine ⟨⟨trivial, hw, rfl⟩, ?_⟩
    simpa only [losses, pack, Dir.losses, List.nil_append, slots, ha, hb] using h
  · exact ⟨⟨hy, hx, rfl⟩, k.perm (.refl _) (.swap ..)⟩
  · exact ⟨⟨hx, hy, rfl⟩, k⟩
  · obtain ⟨hw, ha, hb⟩ := packed_slots_swap hn hij hx hy
    refine ⟨⟨hw, trivial, rfl⟩, ?_⟩
    simpa only [losses, pack, Dir.losses, List.append_nil, slots, ha, hb] using h

theorem pack_replacement (hn : 3 ≤ n) (hij : i ≠ j) (p q : Bool) (hx : 0 < x) (hy : 0 < y) :
    (pack i j p q x y).correct.Valid ∧
      Capacity.Replacement [x,y] (pack i j p q x y).correct.losses := by
  obtain ⟨hu, h⟩ := pack_spec hn hij p q hx hy
  obtain ⟨hu', g⟩ := correct_spec (by omega) hu
  exact ⟨hu', h.replacement g (by simp) (by simp)⟩

/-- `Valid` rules out all the unmatched cases. The two components are in
the order of `Plane.split i u.tag`, not sorted by numerical size. -/
def splitLosses (i : Fin n) (u : Wire n) : Rat × Rat :=
  match u.pos, u.neg with
  | .full w, .empty => (r w i, delta w / r w i)
  | .empty, .full w => (delta w / r w i, r w i)
  | .atom j x, .atom _ y => if i = j then (x,y) else (y,x)
  | _, _ => (0,0)

theorem split_spec (hu : u.Valid) (i : Fin n) :
    Conserved u.losses [(u.splitLosses i).1, (u.splitLosses i).2] := by
  obtain ⟨p, q⟩ := u
  obtain ⟨hp, hq, he⟩ := hu
  cases p <;> cases q <;> simp [Dir.tag, Plane.dual] at he
  · exact (split_full hq i).perm (.refl _) (.swap ..)
  · rename_i j x k y
    have h : Conserved [x,y] [x,y] := .refl (List.forall_mem_cons.mpr
      ⟨hp, List.forall_mem_singleton.mpr hq⟩)
    by_cases hji : i = j
    · simp only [splitLosses, ite_eq_left hji]; exact h
    · simp only [splitLosses, ite_eq_right hji]; exact h.perm (.refl _) (.swap ..)
  · exact split_full hp i

theorem split_replacement (hu : u.Valid) (i : Fin n) :
    Capacity.Replacement u.losses [(u.splitLosses i).1 + 1, (u.splitLosses i).2 + 1] :=
  (split_spec hu i).to_bits

end Wire

#print axioms bit_replacement
#print axioms flip_replacement
#print axioms Wire.pack_tag
#print axioms Wire.pack_spec
#print axioms Wire.pack_replacement
#print axioms Wire.split_spec
#print axioms Wire.split_replacement

end CCV.Four
