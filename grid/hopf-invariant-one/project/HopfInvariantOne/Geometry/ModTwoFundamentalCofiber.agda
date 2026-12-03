{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ModTwoFundamentalCofiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropIsContr)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import HopfInvariantOne.Geometry.InitialSphereKernel as Model
import HopfInvariantOne.Geometry.FirstFiberSharpConnectivity as Sharp

module At (k : ℕ) where
  n = 3 + k
  private module S = Model.Construction (suc k) using (module I; E; P; singleton-iso)
  fundamental : S₊∙ n →∙ EM∙ ℤ/2 n
  fundamental = S.I.fundamental
  private
    connected₂ : isConnected 2 (typ S.P)
    connected₂ = isConnectedRetractFromIso 2 S.singleton-iso (isConnectedSubtr 2 (2 + k)
      (subst (λ t → isConnected t (typ (EM∙ ℤ/2 n))) (+-comm 2 (2 + k)) (isConnectedEM {G' = ℤ/2} n)))
    fibers : isConnectedFun (suc n) (S.I.S.q .fst)
    fibers y = T.rec isPropIsContr (λ p → subst (λ z → isConnected (suc n) (fiber (S.I.S.q .fst) z)) p
      (Sharp.At.connected k)) (isConnectedPath 1 connected₂ (pt S.P) y .fst)
  abstract
    connected : isConnectedFun (suc n) (fundamental .fst)
    connected = isConnectedComp (S.I.coordinate .fst) (S.I.S.q .fst) (suc n)
      (isEquiv→isConnected _ (isoToIsEquiv S.singleton-iso) (suc n)) fibers
    cofiber : isConnected (2 + n) (typ (cofib∙ (fundamental .fst)))
    cofiber = isConnectedCofib n connected
