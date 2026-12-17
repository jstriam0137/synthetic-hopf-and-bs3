{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimSphere where

-- The cofiber of S⁷ → fib(S⁴ → J₂(S⁴)) stabilizes to the
-- eightfold suspension of the loop space of the second stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv; compIso)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; Susp^'; congSuspIso; congSuspEquiv)
open import Cubical.HITs.SmashProduct using (_⋀_; ⋀≃; SuspSmashCommIso)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedCofib; isConnected)
import Cubical.HITs.Pushout as P
import StemSeven.JamesStage as Stage
import SmashTwoSuspensions as Shift
import RimQuotient

module M = Stage.At 2
Q = P.cofib∙ (fst M.rim)
W = Ω M.stage

private
  shift : (n : ℕ) → Iso (S₊∙ (suc (suc n)) ⋀ W) (Susp (Susp (Susp^' n (typ W))))
  shift zero = Shift.For.two W
  shift (suc n) = compIso (SuspSmashCommIso {A = S₊∙ (suc (suc n))} {B = W})
    (congSuspIso (shift n))
  X : Pointed₀
  X = join (S₊ 3) (S₊ 3) , Iso.inv (IsoSphereJoin 3 3) (ptSn 7)
  sphere : S₊∙ 7 ≃∙ X
  sphere = isoToEquiv (invIso (IsoSphereJoin 3 3)) , refl
  module R = RimQuotient.For X (fold⋁ ∘ M.J₂.W)
  rename : typ Q ≃ P.cofib R.gap
  rename = P.pushoutEquiv (λ _ → tt) (fst M.rim) (λ _ → tt) R.gap
    (fst sphere) (idEquiv _) (idEquiv _) refl refl

abstract
  connected : isConnected 11 (typ Q)
  connected = isConnectedCofib 9 {f = fst M.rim} M.rim-connected

  quotient : Susp (typ Q) ≃ Susp^' 8 (typ W)
  quotient = compEquiv (congSuspEquiv rename) (compEquiv R.quotient
    (congSuspEquiv (compEquiv (invEquiv (⋀≃ sphere (idEquiv (typ W) , refl)))
      (isoToEquiv (shift 5)))))
