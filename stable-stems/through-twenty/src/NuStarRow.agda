{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarRow where

-- The additional term at the bottom of the three-cell complex
-- in the h₂h₄ relation factors through H⁵⁷, which vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<-+ˡ; <→≢)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open IsGroupHom
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import SteenrodChains using (Chain; _#_)
open import StableProfiles using (P1; R2)
open import AdamsTerms using (H; module At)
open import FreeSteenrodLayer using (module Layer)
import RestrictRow
import EtaStarCone
import EtaStarSquare

module E = Layer P1 44
private
  module R = RestrictRow.AtLayer P1 43 20
  head = 4 # (4 ∷ [])
  extra = 3 # (8 ∷ 4 ∷ [])
  tail : Chain → Chain
  tail [] = []
  tail (i ∷ l) = l

  abstract
    single : E.term 20 head ≡ Sq.SqRed⁺ 61 4 (E.fundamental 4)
    single = At.R.faithful E.L 65 _ _
      (E.C.actual 20 head refl ∙ sym (At.R.square E.L 61 4 (E.fundamental 4)))

    composite : E.term 20 extra ≡ Sq.SqRed⁺ 57 8 (Sq.SqRed⁺ 53 4 (E.fundamental 3))
    composite = At.R.faithful E.L 65 _ _
      (E.C.actual 20 extra refl ∙ sym (At.R.word-agrees E.L 53 (8 ∷ 4 ∷ []) (E.fundamental 3)))

module On {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ 63 →∙ S₊∙ 60) (r : EtaStarCone.Level.At.Right u a h) where
  private
    module W = EtaStarSquare.At.Over u a h r
    module V = AbGroupStr (snd (H W.A.Cofiber 65))

    abstract
      vanishes : (z : W.A.Cofiber →∙ E.L) → coHomFun∙ 65 z (E.term 20 extra) ≡ 0ₕ∙ 65
      vanishes z = cong (coHomFun∙ 65 z) composite
        ∙ Sq.SqRed⁺-natural 57 8 z (Sq.SqRed⁺ 53 4 (E.fundamental 3))
        ∙ cong (Sq.SqRed⁺ 57 8) (W.off 55 (3 , refl) (λ p → <→≢ (3 , refl) (sym p)) _)
        ∙ pres1 (snd (Sq.SqRed⁺Hom 57 8))

  abstract
    leading : (z : W.A.Cofiber →∙ E.L) → coHomFun∙ 65 z (E.expression 20 (R2 9)) ≡
      Sq.SqRed⁺ 61 4 (coHomFun∙ 61 z (E.fundamental 4))
    leading z = pres· (snd f) (E.term 20 head) (E.expression 20 (tail (R2 9)))
      ∙ cong (coHomFun∙ 65 z (E.term 20 head) V.+_)
        (R.On.leading 8 (12 , refl) {W.A.Cofiber}
          (λ i j → W.small _ (<-+ˡ {k = 45} j)) z extra (tail (tail (R2 9))) tt ∙ vanishes z)
      ∙ V.+IdR _ ∙ cong (coHomFun∙ 65 z) single
      ∙ Sq.SqRed⁺-natural 61 4 z (E.fundamental 4)
      where
      open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
      f : AbGroupHom (H E.L 65) (H W.A.Cofiber 65)
      f = coHomHom∙ {G = ℤ/2} 65 z
