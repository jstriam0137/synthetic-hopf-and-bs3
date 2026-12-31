{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GaneaApproximations where

-- Finite approximations of a connected delooping, obtained from
-- the iterated fibrewise join of the pointed path fibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isContr→Iso)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Unit using (isContrUnit)
open import Cubical.Data.Sigma using (fiberProjEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
open import FiniteApproximations

module Total {X : Type₀} (A B : X → Type₀) where
  private
    O = Σ[ v ∈ Σ X B ] A (fst v)
    l : O → Σ X A
    l ((x , _) , a) = x , a
    r : O → Σ X B
    r = fst
    Y = Σ[ x ∈ X ] J.join (A x) (B x)

    compare : Iso (P.Pushout l r) Y
    Iso.fun compare (P.inl (x , a)) = x , J.inl a
    Iso.fun compare (P.inr (x , b)) = x , J.inr b
    Iso.fun compare (P.push ((x , b) , a) i) = x , J.push a b i
    Iso.inv compare (x , J.inl a) = P.inl (x , a)
    Iso.inv compare (x , J.inr b) = P.inr (x , b)
    Iso.inv compare (x , J.push a b i) = P.push ((x , b) , a) i
    Iso.sec compare (_ , J.inl _) = refl
    Iso.sec compare (_ , J.inr _) = refl
    Iso.sec compare (_ , J.push _ _ _) = refl
    Iso.ret compare (P.inl _) = refl
    Iso.ret compare (P.inr _) = refl
    Iso.ret compare (P.push _ _) = refl

  step : {n : ℕ} → ((x : X) → Approx n (A x)) → Approx n (Σ X A) → Approx n (Σ X B) →
    Approx n Y
  step a l₀ r₀ = via (isoToEquiv compare)
    (pushout l r (sum (λ p → A (fst p)) r₀ (λ p → a (fst p))) l₀ r₀)

module Connected {X : Type₀} (x : X) (c : isConnected 2 X) where
  paths : (n : ℕ) → Approx n (x ≡ x) → (y : X) → Approx n (x ≡ y)
  paths n h y = Tr.rec {n = 1} T.squash₁ (λ p → subst (λ u → Approx n (x ≡ u)) p h)
    (fst (isConnectedPath 1 c x y))

  family : ℕ → X → Type₀
  family zero y = x ≡ y
  family (suc k) y = J.join (x ≡ y) (family k y)

  connected : (k : ℕ) (y : X) → isConnected (suc k) (family k y)
  connected zero y = isConnectedPath 1 c x y
  connected (suc k) y = connected-join 1 (suc k) (connected zero y) (connected k y)

  contractible : (n : ℕ) → Approx n (Σ X (family 0))
  contractible n = via (isoToEquiv (isContr→Iso isContrUnit (isContrSingl x))) T.∣ point ∣₁

  total : (n k : ℕ) → Approx n (x ≡ x) → Approx n (Σ X (family k))
  total n zero h = contractible n
  total n (suc k) h = Total.step (family 0) (family k) (paths n h) (contractible n) (total n k h)

  deloop : (n : ℕ) → Approx n (x ≡ x) → Approx n X
  deloop n h = T.map (cover fst (λ y → subst (isConnected n) (ua (fiberProjEquiv X (family n) y))
    (isConnectedSubtr n 1 (connected n y)))) (total n n h)
