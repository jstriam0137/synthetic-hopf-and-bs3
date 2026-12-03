{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.HighHomotopyCupComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Functions.Embedding using (isEmbedding→hasPropFibers)
open import Cubical.Functions.Fibration using (fiber≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr'; isConnectedPath)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as T
import HopfInvariantOne.Geometry.PositiveCupWhitehead as Positive
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)

private
  paths : (A : Pointed₀) → isConnected 2 (typ A) → (a : typ A) → PT.∥ pt A ≡ a ∥₁
  paths A c a = Iso.inv T.propTruncTrunc1Iso (isConnectedPath 1 c (pt A) a .fst)

  unpoint : {A B : Type₀} (f : A → B) (a : A) (n : ℕ) {b : B} (path : f a ≡ b)
    → isOfHLevelFun n (Ω→ {A = A , a} {B = B , b} (f , path) .fst)
    → isOfHLevelFun n {A = a ≡ a} (cong f)
  unpoint {A} {B} f a n = J (λ b p →
    isOfHLevelFun n (Ω→ {A = A , a} {B = B , b} (f , p) .fst)
    → isOfHLevelFun n {A = a ≡ a} (cong f))
    (subst (isOfHLevelFun n) (funExt λ q → sym (rUnit (cong f q))))

  deloop : (n : ℕ) {A B : Pointed₀} (f : A →∙ B) → isConnected 2 (typ A)
    → isOfHLevelFun n (Ω→ f .fst) → isOfHLevelFun (suc n) (f .fst)
  deloop n {A} f connected loops b = isOfHLevelPath'⁻ n λ x y →
    subst (isOfHLevel n) (sym (fiber≡ {f = f .fst} x y))
      (all (x .fst) (y .fst) (x .snd ∙∙ refl ∙∙ sym (y .snd)))
    where
    L : (a a' : typ A) → Type₀
    L a a' = isOfHLevelFun n {A = a ≡ a'} (cong (f .fst))
    all : (a a' : typ A) → L a a'
    all a a' = PT.rec2 {P = L a a'} (isPropΠ λ u → isPropIsOfHLevel {A = fiber (cong (f .fst)) u} n)
      (λ p q → transport (λ i → L (p i) (q i)) (unpoint (f .fst) (pt A) n (f .snd) loops))
      (paths A connected a) (paths A connected a')

-- Compare only the positive homotopy degrees strictly above k. The
-- unchecked lower degrees can persist in the fibers, up to level 1+k.
criterion : (k d : ℕ) {A B : Pointed₀} (f : A →∙ B) →
  isConnected (2 + k) (typ A) →
  isOfHLevel (k + (3 + d)) (typ A) → isOfHLevel (k + (3 + d)) (typ B) →
  ((j : ℕ) → j ≤ d → isEquiv (ST.map (lift-map (k + suc j) f .fst))) →
  isOfHLevelFun (suc k) (f .fst)
criterion zero d {A} f connected source target test =
  isEmbedding→hasPropFibers (Positive.criterion d f (paths A connected) source target test)
criterion (suc k) d {A} f connected source target test =
  deloop (suc k) f (isConnectedSubtr' (suc k) 2 connected)
    (criterion k d (Ω→ f) (isConnectedPath (2 + k) connected (pt A) (pt A))
      (isOfHLevelPath' (k + (3 + d)) source _ _) (isOfHLevelPath' (k + (3 + d)) target _ _) test)
