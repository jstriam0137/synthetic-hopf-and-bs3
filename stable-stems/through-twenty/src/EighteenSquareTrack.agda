{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenSquareTrack where

-- An explicit based nullhomotopy of twice the square at S¹⁸,
-- uniform in the representative of the seventh stem at S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun; suspFun∙; suspFunComp)
open import Cubical.Homotopy.Group.Base using (∙Π; 1Π)
open import SuspensionComposition using (S; raise; module Along)
open import JoinInterchange using (normalize-many)
import OddSquareTrack as T

module At (f : S₊∙ 15 →∙ S₊∙ 8) where
  private
    u = fst (Along.ordinary 14 7 8 f)
    v = fst (Along.ordinary 14 7 15 f)
    module M = T.Square 14 7 f refl v u refl refl

  abstract
    twice : (x : S₊∙ 25 →∙ S₊∙ 18) (y : S₊∙ 32 →∙ S₊∙ 25) →
      x ≡ raise 14 7 10 f → y ≡ raise 14 7 17 f →
      ∙Π (x ∘∙ y) (x ∘∙ y) ≡ 1Π
    twice x y e d = M.double 264 refl refl (x ∘∙ y)
      (cong suspFun∙ (suspFunComp u v) ∙ T.compose (suspFun u) (suspFun v)
        ∙ cong₂ _∘∙_ (normalize-many 14 7 10 f ∙ sym e) (normalize-many 14 7 17 f ∙ sym d))
