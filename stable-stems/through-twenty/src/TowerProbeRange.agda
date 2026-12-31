{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeRange where

-- The two relations in degree 62 and above do not affect
-- cohomology through degree 60, also after taking the products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Foundations.Equiv using (fiber; invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ConnectedCohomology using (module Pullback)
open import TowerProbe using (P; G; module L)
open import TowerProbeFibres using (f; target; V′; j; U₀; p)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
import StableFiberPullback
import StableFiberCohomology

private
  abstract
    base : isConnected 63 (typ target)
    base = connected-sigma {A = typ (K 62)} {B = λ _ → typ TowerProbeFibres.I.Z} 63 (isConnectedEM 62) (λ _ → isConnectedSubtr 63 1 (isConnectedKn 62))

module S = StableFiberPullback.At 50 f (isConnectedEM 51) (isConnectedSubtr 53 10 base) ℤ/2

-- The Bockstein comparison also needs the connecting homomorphism.
module Sequence = StableFiberCohomology.At.Range 50 f (isConnectedEM 51)
  (isConnectedSubtr 53 10 base) ℤ/2 using (module D; module High; boundary; δ)

private
  abstract
    j-connected : isConnectedFun 62 (fst j)
    j-connected x = isConnectedRetractFromIso 62
      (invIso (fiberProjIso _ (λ x → fst f x ≡ pt target) x)) (isConnectedPath 62 base _ _)

    rising : (n : ℕ) → isConnected n (typ (L.U n))
    rising zero = isConnectedZero _
    rising (suc n) = isConnectedSusp n (rising n)

    right : isConnectedFun 62 {B = typ (K 51) × typ (K 48)} (λ (z : typ V′ × typ (K 48)) → fst j (fst z) , snd z)
    right (x , a) = isConnectedRetractFromIso 62 e
      (isConnected-map-× {A = typ (K 48)} 62 (fst j) j-connected (a , x))
      where
      e : Iso (fiber (λ (z : typ V′ × typ (K 48)) → fst j (fst z) , snd z) (x , a))
        (fiber (λ (z : typ (K 48) × typ V′) → fst z , fst j (snd z)) (a , x))
      Iso.fun e ((b , c) , q) = (c , b) , λ i → snd (q i) , fst (q i)
      Iso.inv e ((b , c) , q) = (c , b) , λ i → snd (q i) , fst (q i)
      Iso.sec e _ = refl
      Iso.ret e _ = refl

abstract
  source : isConnected 42 (typ U₀)
  source = connected-sigma {A = typ P} {B = λ _ → typ V′ × typ (K 48)} 42 (isConnectedSubtr 42 1 (rising 43)) (λ _ →
    connected-sigma {A = typ V′} {B = λ _ → typ (K 48)} 42 (isConnectedSubtr 42 10 S.connected)
      (λ _ → isConnectedSubtr 42 7 (isConnectedEM 48)))

  connected : isConnectedFun 62 (fst p)
  connected = isConnected-map-× {A = typ P} 62 (λ (z : typ V′ × typ (K 48)) → fst j (fst z) , snd z) right

module In (n : ℕ) (b : 2 + n ≤ 62) where
  module A = Pullback ℤ/2 n j (isConnectedFun≤ (2 + n) 62 (fst j) b j-connected)
  module B = Pullback ℤ/2 n p (isConnectedFun≤ (2 + n) 62 (fst p) b connected)
  e : AbGroupEquiv (H G n) (H U₀ n)
  e = B.cohomology-equivalence
  abstract
    pull : (x : fst (H V′ n)) → T.∥ Σ[ y ∈ fst (H (K 51) n) ] coHomFun∙ n j y ≡ x ∥₁
    pull x = T.∣ invEq (fst A.cohomology-equivalence) x , secEq (fst A.cohomology-equivalence) x ∣₁

pull54 = In.pull 54 (6 , refl)
pull59 = In.pull 59 (1 , refl)
