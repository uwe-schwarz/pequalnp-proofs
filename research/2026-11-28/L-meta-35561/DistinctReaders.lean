import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_35561.Distinct

def graph (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) ||
  (x 0 && x 5) || (x 1 && x 5) || (x 4 && x 5) ||
  (x 0 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) ||
  (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7)

def withZero (a b : Bool) : Fin 8 → Bool := ![true,a,false,b,false,false,false,false]
def withFour (a b : Bool) : Fin 8 → Bool := ![false,a,false,b,true,false,false,false]

theorem exposesBoth : ∀ a b : Bool, graph (withZero a b) = b ∧ graph (withFour a b) = a := by decide

theorem noCommonReader : ¬∃ (h : Bool → Bool → Bool) (atZero atFour : Bool → Bool),
    (∀ a b : Bool, atZero (h a b) = graph (withZero a b)) ∧
    (∀ a b : Bool, atFour (h a b) = graph (withFour a b)) := by decide +kernel

end PEqualNP.Outside.L_meta_35561.Distinct
