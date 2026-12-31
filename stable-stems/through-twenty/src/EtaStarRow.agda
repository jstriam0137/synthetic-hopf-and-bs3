{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaStarRow where

-- On the three-cell complex C(c), all but the leading term of the
-- h₁h₄ relation in R₂ vanish. In particular there is no Sq¹⁰ on
-- the bottom 53-dimensional class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<-+ˡ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import SteenrodChains using (Chain; _#_)
open import StableProfiles using (P1; R2)
open import AdamsTerms using (module At)
open import FreeSteenrodLayer using (module Layer)
import RestrictRow
import EtaStarCone
import EtaStarSquare

module E = Layer P1 44
private
  module R = RestrictRow.AtLayer P1 43 18
  head = 4 # (2 ∷ [])
  tail : Chain → Chain
  tail [] = []
  tail (i ∷ l) = l

  abstract
    single : E.term 18 head ≡ Sq.SqRed⁺ 61 2 (E.fundamental 4)
    single = At.R.faithful E.L 63 _ _
      (E.C.actual 18 head refl ∙ sym (At.R.square E.L 61 2 (E.fundamental 4)))

module On {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ 61 →∙ S₊∙ 60) (r : EtaStarCone.At.Right u a h) where
  private module W = EtaStarSquare.At.Over u a h r

  abstract
    leading : (z : W.A.Cofiber →∙ E.L) → coHomFun∙ 63 z (E.expression 18 (R2 8)) ≡
      Sq.SqRed⁺ 61 2 (coHomFun∙ 61 z (E.fundamental 4))
    leading z = R.On.leading 8 (10 , refl) {W.A.Cofiber}
      (λ i j → W.small _ (<-+ˡ {k = 45} j)) z head (tail (R2 8)) tt
      ∙ cong (coHomFun∙ 63 z) single
      ∙ Sq.SqRed⁺-natural 61 2 z (E.fundamental 4)
