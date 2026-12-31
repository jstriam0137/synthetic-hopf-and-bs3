{-# OPTIONS --safe --cubical --guardedness #-}
module FifthOfFifteen where

-- For a homomorphism out of C₁₅ one only has to test three
-- times the generator to detect its restriction to five-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)

module At {L G : Group₀} (c : Comm L) (input : GroupEquiv (ℤGroup/ 15) L) (f : GroupHom L G) where
  private
    module Input = Chart 14 L input
    scale = Torsion.scale L c 3
  α = fst scale Input.generator
  value = fst f α

  abstract
    order : Period 5 G value
    order = send {n = 5} f α (sym (multiply L Input.generator 5 3) ∙ Input.period Input.generator)

    killed : isInKer f α → (x : fst L) → Period 5 L x → isInKer f x
    killed z x t = let y , r = Input.divide 4 3 refl x t
                       k = fst (invEq (fst input) y)
      in cong (fst f) (sym (sym (homPresℤ· scale Input.generator (pos k))
        ∙ cong (fst scale) (Input.generates y) ∙ r))
        ∙ homPresℤ· f α (pos k) ∙ cong (pos k ℤ[ G ]·_) z ∙ rUnitℤ· G (pos k)
