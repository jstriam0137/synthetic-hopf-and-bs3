{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdBound where

-- The only uncancelled factors are 2, 3 and 5, each once.
-- Calculate with the six powers in factored form throughout.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import FourteenThirdCircle using (G; comm)
import StemSeven.CoprimeSplit as CRT
import NineIncidence as Nine
import FourteenThirdUpper as Upper
import FourteenThirdLower as Lower
open IsGroupHom

private
  module Cancel (small : Reduced 2 G) where
    P : ℕ → fst G → Type₀
    P n x = pos n ℤ[ G ]· x ≡ 1π' 17

    abstract
      remove : (d : ℕ) (x : fst G) → P (2 · d) (pos 2 ℤ[ G ]· x) → P (2 · d) x
      remove d x r = multiply G x 2 d ∙ small _ (cong (pos 2 ℤ[ G ]·_)
        (sym (multiply G x 2 d) ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm 2 d)
          ∙ multiply G x d 2) ∙ sym (multiply G _ 2 d) ∙ r)

      four : (x : fst G) → P 10 (pos 4 ℤ[ G ]· x) → P 10 x
      four x r = remove 5 x (remove 5 _ (cong (pos 10 ℤ[ G ]·_) (sym (multiply G x 2 2)) ∙ r))

      derive : (x : fst G) → P 10 (Lower.W x) → P 30 x
      derive x e = remove 15 x (remove 15 _ (multiply G _ 10 3 ∙ remove 5 _ (four _ (four _ e))))

module With (reduced : Reduced 2 G)
  (seven : Exponent 2 (π'Gr 6 (S₊∙ 3)))
  (e : Exponent 5 (π'Gr 15 Upper.Five.Y))
  (f : Exponent 1 (π'Gr 15 Upper.Six.Y))
  (g : Exponent 1 (π'Gr 15 Upper.Seven.Y))
  (h : Exponent 2 (π'Gr 15 Upper.Eight.Y)) where

  abstract
    exponent : Exponent 30 G
    exponent x = Cancel.derive reduced x (T.rec {A = Nine.Model}
      {P = pos 10 ℤ[ G ]· Lower.W x ≡ 1π' 17} (S.squash₂ _ _)
      (λ s → Lower.On.Bound.exponent s seven (Upper.On.exponent s e f g h) x) Nine.stages)

C₃ = Torsion.group G comm 3
C₅ = Torsion.group G comm 5
P = DirProd (ℤGroup/ 2) (DirProd C₃ (ℤGroup/ 5))

module Split (e : Exponent 30 G) (two : GroupEquiv (ℤGroup/ 2) (Torsion.group G comm 2)) where
  private module M = CRT.On G comm using (module Split; full)
  module E = M.Split 2 15 (inverse 2 15 1 7 refl) using (equivalence)
  module F = M.Split 3 5 (inverse 3 5 2 3 refl) using (equivalence)
  abstract
    chart : GroupEquiv (ℤGroup/ 5) C₅ → GroupEquiv P G
    chart five = compGroupEquiv (CRT.product two
      (compGroupEquiv (CRT.product idGroupEquiv five) F.equivalence))
      (compGroupEquiv E.equivalence (M.full 30 e))
