/- Which worlds the proof of consistency covers, said once for both of its halves: that a world which came by the rules is covered (came_listed.lean), beside the kernel's rules, and that a covered world proves no falsehood (world_consistent.lean), beside MetaLean. -/
import linked
namespace Language.Kernel

/-- Its types with cases, equalities and quotients are laid out so, what else it has came after them, one declaration after the other, and nothing in it is only supposed but its types, its texts and what belongs to its quotients. -/
def World.Covered (world : World) : Prop :=
  ∃ (chains : List Links) (layers : List Layer) (equalities : List Equating) (parting : Option Parting) (all : Dependences) (values : Int → Option Term),
    world.Linked chains layers equalities ∧ world.Divided chains layers equalities parting ∧ world.Grew (world.basis chains layers equalities parting) all values ∧
      ∀ id declared, world.declared id = some declared → declared.kind = .postulate → world.block id ≠ none ∨ world.text = some (.constant id []) ∨ (∃ one ∈ parting, id ∈ one.ids) ∨ declared.type = Quotients.former
end Language.Kernel
