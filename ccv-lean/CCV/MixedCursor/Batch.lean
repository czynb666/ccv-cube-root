import CCV.BuildCursor.Compose

namespace CCV.MixedCursor
open BuildCursor

/-- Adding an outer dimension multiplies the stride independently of the
    inner builder, whose actual size need not be unfolded by the kernel. -/
theorem more {z i : Nat} {α β : Type} {a : E → E → Plan α} {p : Nat → Nat → Sharing.Build β}
    {rel : α → β → Prop} {n t : E}
    (each : ∀ r, Models z i (Table z i rel) (tabulate n t (a r))
      (Sharing.parB (val z i n) (val z i t) (p (val z i r)))) :
    Models z i (Table z i (Table z i rel))
      (tabulate n (n*t) fun r => tabulate n t (a r))
      (Sharing.parB (val z i n) (val z i n * val z i t) fun r =>
        Sharing.parB (val z i n) (val z i t) (p r)) :=
  tabulate_models (n := n*t) (p := fun r => Sharing.parB (val z i n) (val z i t) (p r))
    each (fun _ _ _ => rfl)

end CCV.MixedCursor
