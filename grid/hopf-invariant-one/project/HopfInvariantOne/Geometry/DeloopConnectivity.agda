{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.DeloopConnectivity where

-- Delooping connectivity with explicit connectedness hypotheses.  The
-- simply connected target supplies connected fibers; looping does not
-- silently discard a possible component obstruction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber; equivToIso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as T
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)

private
  variable
    ℓ : Level

connected-sigma : {A : Type ℓ} {B : A → Type ℓ} (n : ℕ)
  → isConnected n A → ((a : A) → isConnected n (B a))
  → isConnected n (Σ A B)
connected-sigma {A = A} {B = B} n base fibers = connectedFunPresConnected n base
  (λ a → isConnectedRetractFromIso n (invIso (fiberProjIso A B a)) (fibers a))

deloop-connected-type : (n : ℕ) (X : Pointed ℓ)
  → isConnected 2 (typ X) → isConnected n (typ (Ω X))
  → isConnected (suc n) (typ X)
deloop-connected-type n X connected loops = isConnectedPoint2 n (pt X)
  (λ x → isConnectedRetractFromIso n
    (iso (λ { (tt , p) → p }) (λ p → tt , p) (λ _ → refl) (λ { (tt , p) → refl }))
    (T.rec isPropIsContr
      (λ path → subst (λ y → isConnected n (pt X ≡ y)) path loops)
      (isConnectedPath 1 connected (pt X) x .fst)))

deloop-connected-map : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B)
  → isConnected 2 (typ A) → isConnected 3 (typ B)
  → isConnectedFun n (Ω→ f .fst) → isConnectedFun (suc n) (f .fst)
deloop-connected-map {A = A} {B = B} n f connectedA connectedB loops b =
  T.rec isPropIsContr
    (λ path → subst (λ y → isConnected (suc n) (fiber (f .fst) y)) path at-base)
    (isConnectedPath 1 (isConnectedSubtr 2 1 connectedB) (pt B) b .fst)
  where
  fiber-connected : isConnected 2 (typ (fiber∙ f))
  fiber-connected = connected-sigma 2 connectedA
    (λ a → isConnectedPath 2 connectedB (f .fst a) (pt B))

  fiber-loop-connected : isConnected n (typ (Ω (fiber∙ f)))
  fiber-loop-connected = isConnectedRetractFromIso n
    (equivToIso (loop-fiber-equivalence 1 f .fst)) (loops refl)

  at-base : isConnected (suc n) (typ (fiber∙ f))
  at-base = deloop-connected-type n (fiber∙ f) fiber-connected fiber-loop-connected
