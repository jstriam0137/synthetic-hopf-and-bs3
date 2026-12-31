{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixfoldTest where

-- The possible degrees on the fivefold product of S⁶ are multiples
-- of six. The same argument applies to any coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import StemSeven.JamesDimension using (Dimension; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

S = S₊ 6
power : (A : Type₀) → ℕ → Type₀
power A zero = Unit
power A (suc n) = A × power A n

size : ℕ → ℕ
size zero = 0
size (suc n) = 6 + size n

abstract
  product : {m n : ℕ} {A B : Type₀} → Dimension m A → Dimension n B → Dimension (m + n) (A × B)
  product {m} {n} a b F c = T.map (λ h x → h (fst x) (snd x))
    (a (λ x → (y : _) → F (x , y)) λ x →
      section-connectivity n b (suc m) (λ y → F (x , y)) (λ y → c (x , y)))

  dim : (k : ℕ) → Dimension (size k) (power S k)
  dim zero = Dim.unit
  dim (suc k) = product {m = 6} {n = size k} (Dim.sphere 6) (dim k)

private
  abstract
    loops : (n k : ℕ) (Y : Pointed₀) → isConnected (n + k) (typ Y) → isConnected k (typ ((Ω^ n) Y))
    loops zero k Y c = c
    loops (suc n) k Y c = isConnectedPath k (loops n (suc k) Y (subst (λ d → isConnected d (typ Y)) (sym (+-suc n k)) c)) _ _

    raise : (d : ℕ) (Y : Pointed₀) → isConnected (6 + d) (typ Y) →
      isConnected d (S₊∙ 6 →∙ Y)
    raise d Y c = isConnectedRetractFromIso d (IsoSphereMapΩ {A = Y} 6) (loops 6 d Y c)

abstract
  quiet : (k : ℕ) (Y : Pointed₀) → isConnected (3 + size k) (typ Y) →
    isOfHLevel (4 + size k) (typ Y) → (f : power S (suc k) → typ Y) →
    T.∥ ((x : power S (suc k)) → f x ≡ pt Y) ∥₁
  quiet zero Y c l f = T.map (λ h x → choose h (fst x))
    (Dim.inhabited (isConnectedPath 1 (isConnectedSubtr 2 1 c) (f (ptSn 6 , tt)) (pt Y)))
    where
    choose : f (ptSn 6 , tt) ≡ pt Y → (x : S) → f (x , tt) ≡ pt Y
    choose h = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → ptSn 6) 3
      (λ x → (f (x , tt) ≡ pt Y) , isOfHLevelPath' 3 l _ _)
      (isConnectedPoint 3 (isConnectedSubtr 4 3 (sphereConnected 6)) _)) (λ _ → h)
  quiet (suc k) Y c l f = T.rec T.squash₁ step
    (dim (suc k) (λ x → f (ptSn 6 , x) ≡ pt Y) λ x →
      isConnectedSubtr (suc (size (suc k))) 1 (isConnectedPath (2 + size (suc k)) c _ _))
    where
    W : Pointed₀
    W = (S₊∙ 6 →∙ Y) , const∙ (S₊∙ 6) Y
    step : ((x : power S (suc k)) → f (ptSn 6 , x) ≡ pt Y) →
      T.∥ ((x : power S (suc (suc k))) → f x ≡ pt Y) ∥₁
    step h = T.map (λ p x → cong (λ z → fst z (fst x)) (p (snd x)))
      (quiet k W (raise (3 + size k) Y c)
        (isConnected→∙ {A = S₊∙ 6} {B = Y} 7 (3 + size k) (sphereConnected 6) l)
        (λ x → (λ t → f (t , x)) , h x))
