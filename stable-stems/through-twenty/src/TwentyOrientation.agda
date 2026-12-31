{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyOrientation where

-- Normalize any integral marking by taking its image of 3 at the
-- prime 2. This does not require the marking to respect κν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fsuc; fone)
import Cubical.Data.Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import DyadicPowers using (module Op; dyadic; natural)
open import ChosenCharts using (C)
open import KappaNuSquare using (X)
open import TwentyBinaryChart using (module P)
open import TwentyConeDetection using (Primitive)
import TwentyConeGenerator
open IsGroupHom

module From (e : GroupEquiv (C 24) X) where
  private
    u : fst (C 24)
    u = fsuc (fsuc fone)
    f = GroupEquiv→GroupHom e

    abstract
      order : dyadic (C 24) 3 u ≡ Op.1g (C 24)
      order = refl

      long : dyadic (C 24) 2 u ≡ Op.1g (C 24) → Cubical.Data.Empty.⊥
      long h = snotz (cong fst h)

  x : fst X
  x = fst f u

  private
    abstract
      eight : dyadic X 3 x ≡ Op.1g X
      eight = sym (natural f 3 u) ∙ cong (fst f) order ∙ pres1 (snd f)

      primitive-axis : Primitive x
      primitive-axis p = long (sym (retEq (fst e) _) ∙ cong (invEq (fst e))
        (natural f 2 u ∙ cong (dyadic X 2) (sym (P.read x T.∣ 3 , eight ∣₁))
          ∙ sym (natural P.put 2 _) ∙ cong (fst P.put) p ∙ pres1 (snd P.put)
          ∙ sym (pres1 (snd f))) ∙ retEq (fst e) _)

  open TwentyConeGenerator.Axis x primitive-axis eight public using (chart; generator; multiple)
