{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopAttachmentColumn where

-- For a cell of dimension 2(n+K) attached to S^(n+K), the raw
-- classes in degree 2n+K after looping K times are represented
-- by at most two values. The quotient onto the top cell supplies
-- the bound. Here K ≤ n − 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Pushout.Properties using (Iso-cofibInr-Susp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; flipΩPath)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import JamesLoopGap using (unit; loop-connected)
import LoopSphereGap
open LoopSphereGap using (below)
import ThinCohomology
open ThinCohomology using (Thin)
import FiberGap
open FiberGap.With ℤ/2 using (Gap; by-map)

module At (K a : ℕ) where
  module Range = LoopSphereGap.At K a
  open Range using (v; n; t; b; z)
  d = suc (K + suc t)
  open ThinCohomology.At (v K) using (Raw; sphere; along; point; module Along)
  u = suc (K + v K)

  private
    abstract
      top : (k : ℕ) → Raw (typ ((Ω^ k) (S₊∙ (2 + (k + v K)))))
      top zero = sphere
      top (suc k) = subst (λ X → Raw (typ X))
        (sym (flipΩPath {A = S₊∙ (3 + (k + v K))} k))
        (along _ (unit (suc (k + v K)) k (suc z) (below {k} {suc z} ((b + k) , solveℕ!))) (top k))

  module Attachment (w : S₊∙ u →∙ S₊∙ d) where
    module C = PointedArrow w using (Cofiber; quotient)
    X = (Ω^ K) C.Cofiber
    private
      j = C.quotient
      module J = PointedArrow j using (Cofiber; quotient)
      p = J.quotient
      module Q = Cogap j using (module Connectivity; cogap)
      Y = (Ω^ K) J.Cofiber
      f = Ω^→ K p
      high : isConnectedFun (suc u) (fst j)
      high = inrConnected (suc u) _ (fst w) (isConnected→isConnectedFun _ (sphereConnected u))

      abstract
        small : Gap z (typ (fiber∙ f))
        small = by-map z (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) (suc z))
          (by-map z (fst (Ω^→ K Q.cogap)) (isConnectedFun≤ (suc z) _ _
            (below {K} {suc z} ((K + t) , solveℕ!))
            (isConnectedΩ^→ ((K + suc t) + u) K Q.cogap
              (Q.Connectivity.cogap-connected d u (sphereConnected d) high)))
            (subst {x = Range.d} (λ j → Gap z (typ ((Ω^ K) (S₊∙ j))))
              solveℕ! Range.gap))
          where
          e : (Ω^ K) (fiber∙ p) ≃∙ fiber∙ f
          e = loop-fiber-equivalence K p

        base : isConnected (suc z) (typ Y)
        base = loop-connected K (suc z) J.Cofiber
          (subst {x = 2 + u} (λ i → isConnected i (typ J.Cofiber)) solveℕ!
            (isConnectedCofib u {f = fst j} high))

        conn : isConnectedFun (suc n) (fst f)
        conn = isConnectedFun≤ (suc n) _ _ (below {K} {suc n} (0 , solveℕ!))
          (isConnectedΩ^→ d K p (inrConnected (suc d) _ (fst j)
            (isConnected→isConnectedFun (suc d) (sphereConnected d))))

        thin : Raw (typ Y)
        thin = T.rec (isPropΠ λ _ → isPropΠ λ _ → T.squash₁) (λ p →
          subst (λ Z → Raw (typ ((Ω^ K) Z)))
            (sym (ua∙ {A = J.Cofiber} {B = S₊∙ (suc u)} e p)) (top K)) path
          where
          e : typ J.Cofiber ≃ S₊ (suc u)
          e = isoToEquiv (Iso-cofibInr-Susp w)
          path : T.∥ fst e (pt J.Cofiber) ≡ pt (S₊∙ (suc u)) ∥₁
          path = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
            (isConnectedSubtr 2 u (subst {x = 2 + u} (λ i → isConnected i (S₊ (suc u)))
              solveℕ! (sphereConnected (suc u)))) _ _))

    abstract
      loops : Thin (0ₕ∙ z {G = ℤ/2} {A = X})
      loops = point X (Along.descend f (suc (n + K)) (suc n) solveℕ!
        (isConnectedSubtr (2 + (n + K)) (suc t)
          (subst {x = suc z} (λ i → isConnected i (typ Y)) solveℕ! base))
        conn small thin)
