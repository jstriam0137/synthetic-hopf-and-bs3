{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifteenPart where

-- The subgroup of π₁₀(S³) killed by 15 is cyclic of order 15.
-- Its marked generator is also a generator of the entire group if
-- the two-torsion vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
import StemThree.CyclicPower as CP
open import StemSeven.FromThree using (S; Fifteen)
open import StemSeven.TripleBottom using (OddThree)
open import StemSeven.SixOdd using (module Low)
open import StemSeven.FifteenIndex using (module Order15)
open import StemSeven.StableBounds using (pair)
import StemSeven.CoprimeSplit as CRT
import StemSeven.TorsionTransfer as TT

private
  module H = GroupStr (snd S)
  module ThreeFive = CRT.On.Split S (π'-comm 8 {A = S₊∙ 3}) 3 5 (TT.inverse 3 5 2 3 refl)

  abstract
    restrict : Bound 3 (fst (Low.group 9)) → Bound 3 (fst (Low.group 3))
    restrict b l f = T.map (λ { (label , ok) → label , λ i j e →
      kerGroup≡ (Low.scale 3) (cong fst (ok i j e)) }) (b l (λ i →
        fst (f i) , multiply S (fst (f i)) 3 3
          ∙ cong (pos 3 ℤ[ S ]·_) (snd (f i)) ∙ rUnitℤ· S (pos 3)))

module On (a : OddThree) where
  x = fst a
  private
    p = fst (snd a)
    module Y = Order15 S x p (fst (snd (snd a))) (snd (snd (snd a)))
    module B = CP.Generated S x 14 p
    K = Low.group 15
    f : Fin 15 → fst K
    f i = B.map i , homPresℤ· (Low.scale 15) x (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ S ]·_) p ∙ rUnitℤ· S (pos (fst i))

  abstract
    size : Bound 3 (fst (Low.group 9)) → GroupEquiv (ℤGroup/ 5) (Low.group 5) → Bound 15 (fst K)
    size b c = group-equiv-bound ThreeFive.equivalence
      (pair (restrict b) (group-equiv-bound c (fin-bound 5)))

  module Part (b : Bound 15 (fst K)) where
    chart : GroupEquiv (ℤGroup/ 15) K
    chart = (f , finite-equivalence {m = 15} (GroupStr.is-set (snd K)) b f
      (λ e → Y.mono (cong fst e))) ,
      makeIsGroupHom (λ i j → kerGroup≡ (Low.scale 15) (IsGroupHom.pres· (snd B.hom) i j))

    at-one : fst (fst (fst chart) (1 , tt)) ≡ x
    at-one = H.·IdR x

  full : Bound 15 (fst S) → Fifteen
  full b = (B.map , finite-equivalence {m = 15} H.is-set b B.map Y.mono) , snd B.hom
