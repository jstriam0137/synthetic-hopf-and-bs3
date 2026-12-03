{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.TwoFundamentalSmashDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedRetractFromIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHom≅coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.ModTwoFundamentalCofiber as F
import HopfInvariantOne.Geometry.CofiberCohomologyExact as LES
import HopfInvariantOne.Geometry.SmashCofiberSpace as Left
import HopfInvariantOne.Geometry.SmashCofiberRightCohomology as Right
open import HopfInvariantOne.Serre.SmashConnected using (smash-connected)
open import HopfInvariantOne.Serre.UniversalTransgressionCoefficients using (below-connectivity)

module Restriction (d : ℕ) {X Y : Pointed₀} (f : X →∙ Y) (connected : isConnected (3 + d) (typ (cofib∙ (f .fst)))) where
  private
    module E = LES.Exact f ℤ/2 (suc d) using (restriction; kernel-to-image; quotient-pullback)
    C = cofib∙ (f .fst)
    ctr = isOfHLevelRespectEquiv 0 (coHom≅coHomRed d ℤ/2 C .fst) (below-connectivity C ℤ/2 d connected)
  abstract
    injective : isInjective E.restriction
    injective x e = PT.rec (AbGroupStr.is-set (coHomRedGr (suc d) ℤ/2 Y .snd) _ _)
      (λ { (y , p) → sym p ∙ cong (E.quotient-pullback .fst) (isContr→isProp ctr y (0ₕ∙ (suc d)))
        ∙ IsGroupHom.pres1 (E.quotient-pullback .snd) }) (E.kernel-to-image x e)

module At (i j : ℕ) where
  p = 3 + i
  q = 3 + j
  private
    K = EM∙ ℤ/2
    S = S₊∙
    u = F.At.fundamental i
    v = F.At.fundamental j
    a = u ⋀→∙ idfun∙ (K q)
    b = idfun∙ (S p) ⋀→∙ v
    module A = LES.Exact a ℤ/2 (p + q) using (restriction)
    module B = LES.Exact b ℤ/2 (p + q) using (restriction)
    left-connected : isConnected (2 + (p + q)) (typ (cofib∙ (a .fst)))
    left-connected = isConnectedRetractFromIso _ (equivToIso (Left.cofiberSmashEquiv u (K q) .fst))
      (smash-connected (cofib∙ (u .fst)) (K q) p (2 + j) (F.At.cofiber i) (isConnectedEM q))
    right-connected : isConnected (2 + (p + q)) (typ (cofib∙ (b .fst)))
    right-connected = subst (λ k → isConnected k (typ (cofib∙ (b .fst)))) (cong suc (+-suc p q))
      (isConnectedRetractFromIso _ (equivToIso (Right.Construction.equivalence (S p) v .fst))
        (smash-connected (S p) (cofib∙ (v .fst)) (2 + i) q (sphereConnected p) (F.At.cofiber j)))
  read : AbGroupHom (coHomRedGr (p + q) ℤ/2 (K p ⋀∙ K q)) (coHomRedGr (p + q) ℤ/2 (S p ⋀∙ S q))
  read = compGroupHom A.restriction B.restriction
  abstract
    injective : isInjective read
    injective x eq = Restriction.injective ((2 + i) + q) a left-connected x
      (Restriction.injective ((2 + i) + q) b right-connected (A.restriction .fst x) eq)
