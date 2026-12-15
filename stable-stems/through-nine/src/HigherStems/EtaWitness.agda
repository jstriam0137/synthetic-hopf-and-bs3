{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EtaWitness where

-- Closed Sq² witnesses for the literal suspended Hopf maps used by the
-- eleventh companion and its eta-square tail. The sphere-family proof
-- and the raw/normalized suspension comparison follow the existing
-- StemSeven.TwoRims construction; the actual higher maps remain specified.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso; compIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; isProp≤; <→≢; ≤-trans; ≤-sucℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open S¹Hopf using (TotalHopf→JoinS¹S¹; JoinS¹S¹→TotalHopf;
  JoinS¹S¹→TotalHopf→JoinS¹S¹; TotalHopf→JoinS¹S¹→TotalHopf)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
import StemSeven.TopWitness as Top
import StemSeven.EtaPre as Pre
import HigherStems.EtaCube as Cube

private
  module H = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north S¹Hopf.HopfSuspS¹
    (idEquiv (S₊ 1)) (isoToEquiv (compIso (iso TotalHopf→JoinS¹S¹ JoinS¹S¹→TotalHopf
       JoinS¹S¹→TotalHopf→JoinS¹S¹ TotalHopf→JoinS¹S¹→TotalHopf) (IsoSphereJoin 1 1)))
  module S = Iter.SphereMap 2 1 H.projection

  abstract
    base : SqW.Witness (cofib∙ H.projection) 2 2 ≤-refl
    base = Top.On.witness (cofib∙ H.projection) 1 PT.∣ H.classes ∣₁

  module D = S.Square 2 2 ≤-refl base

  iter : (m : ℕ) → S₊∙ (3 + m) →∙ S₊∙ (2 + m)
  iter 0 = HopfMap
  iter (suc m) = suspMap (2 + m) (iter m)

  usual : (m : ℕ) → suspFun (fst (iter m)) ≡ fst (iter (suc m))
  usual m k north = north
  usual m k south = merid north (~ k)
  usual m k (merid a i) = compPath-filler (merid (fst (iter m) a)) (sym (merid north)) k i

  raw : (m : ℕ) → S₊ (3 + m) → S₊ (2 + m)
  raw 0 = H.projection
  raw (suc m) = suspFun (raw m)

  abstract
    compare : (m : ℕ) → raw m ≡ fst (iter m)
    compare 0 = refl
    compare (suc m) = cong suspFun (compare m) ∙ usual m

  abstract
    at-five : SqW.Witness (cofib∙ (fst (Cube.eta 0))) 5 2 (3 , refl)
    at-five = subst (λ f → SqW.Witness (cofib∙ f) 5 2 (3 , refl)) (compare 3)
      (subst (SqW.Witness (cofib∙ (S.iter 3)) 5 2)
        (isProp≤ (D.bound 3) (3 , refl)) (D.persists 3))

bound : (k : ℕ) → 2 ≤ 5 + k
bound 0 = 3 , refl
bound (suc k) = ≤-trans (bound k) ≤-sucℕ

abstract
  -- Induct directly on the specified normalized maps. This avoids
  -- comparing two fully expanded long suspension expressions at a numeral.
  witness : (k : ℕ) → SqW.Witness (cofib∙ (fst (Cube.eta k))) (5 + k) 2 (bound k)
  witness 0 = at-five
  witness (suc k) = subst
    (λ f → SqW.Witness (cofib∙ f) (6 + k) 2 (bound (suc k)))
    (cong fst (Pre.With.to-normal (Cube.eta k)))
    (SqW.suspend-attachment (fst (Cube.eta k)) (5 + k) 2
      (bound k) (bound (suc k)) (witness k))

  sq20 : SqW.Witness (cofib∙ (fst (Cube.eta 15))) 20 2 (18 , refl)
  sq20 = subst (SqW.Witness (cofib∙ (fst (Cube.eta 15))) 20 2)
    (isProp≤ (bound 15) (18 , refl)) (witness 15)

  sq21 : SqW.Witness (cofib∙ (fst (Cube.eta 16))) 21 2 (19 , refl)
  sq21 = subst (SqW.Witness (cofib∙ (fst (Cube.eta 16))) 21 2)
    (isProp≤ (bound 16) (19 , refl)) (witness 16)

  sq22 : SqW.Witness (cofib∙ (fst (Cube.eta 17))) 22 2 (20 , refl)
  sq22 = subst (SqW.Witness (cofib∙ (fst (Cube.eta 17))) 22 2)
    (isProp≤ (bound 17) (20 , refl)) (witness 17)

  sq23 : SqW.Witness (cofib∙ (fst (Cube.eta 18))) 23 2 (21 , refl)
  sq23 = subst (SqW.Witness (cofib∙ (fst (Cube.eta 18))) 23 2)
    (isProp≤ (bound 18) (21 , refl)) (witness 18)
