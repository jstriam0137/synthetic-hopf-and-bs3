{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupLoopSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; lift-map-comp)
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.FiniteLoopProductCoordinates as Coords

-- Concatenation in the final path space of a positive iterated loop.
-- This uses the same inward iteration as the scalar suspension squares.
multiply : (k : ℕ) (X : Pointed₀) → typ (Loops (suc k) X) → typ (Loops (suc k) X) → typ (Loops (suc k) X)
multiply zero X = _∙_
multiply (suc k) X = multiply k (Ω X)
right-unit : (k : ℕ) (X : Pointed₀) (a : typ (Loops (suc k) X)) → multiply k X a (pt (Loops (suc k) X)) ≡ a
right-unit zero X a = sym (rUnit a)
right-unit (suc k) X = right-unit k (Ω X)
left-unit : (k : ℕ) (X : Pointed₀) (a : typ (Loops (suc k) X)) → multiply k X (pt (Loops (suc k) X)) a ≡ a
left-unit zero X a = sym (lUnit a)
left-unit (suc k) X = left-unit k (Ω X)
preserves : (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) (a b : typ (Loops (suc k) X)) →
  lift-map (suc k) f .fst (multiply k X a b) ≡ multiply k Y (lift-map (suc k) f .fst a) (lift-map (suc k) f .fst b)
preserves zero f = Ω→pres∙ f
preserves (suc k) f = preserves k (Ω→ f)

module Fold (k : ℕ) (X : Pointed₀) where
  T = Loops (suc k) X
  total : (n : ℕ) → (F.Fin n → typ T) → typ T
  total zero a = pt T
  total (suc n) a = multiply k X (a F.zero) (total n (λ j → a (F.suc j)))
  zero-sum : (n : ℕ) (a : F.Fin n → typ T) → ((i : F.Fin n) → a i ≡ pt T) → total n a ≡ pt T
  zero-sum zero a p = refl
  zero-sum (suc n) a p = cong₂ (multiply k X) (p F.zero) (zero-sum n _ (λ j → p (F.suc j))) ∙ left-unit k X _
  sparse : {n : ℕ} (i : F.Fin n) (a : F.Fin n → typ T) → ((j : F.Fin n) → (j ≡ i → ⊥) → a j ≡ pt T) → total n a ≡ a i
  sparse {suc n} F.zero a p = cong (multiply k X (a F.zero)) (zero-sum n _ (λ j → p (F.suc j) FP.snotz)) ∙ right-unit k X _
  sparse {suc n} (F.suc i) a p = cong₂ (multiply k X) (p F.zero FP.znots)
    (sparse i _ (λ j ne → p (F.suc j) (λ e → ne (FP.injSucFin e)))) ∙ left-unit k X _

map-fold : (k : ℕ) {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) (a : F.Fin n → typ (Loops (suc k) X)) →
  lift-map (suc k) f .fst (Fold.total k X n a) ≡ Fold.total k Y n (λ j → lift-map (suc k) f .fst (a j))
map-fold k f zero a = lift-map (suc k) f .snd
map-fold k {X} {Y} f (suc n) a = preserves k f (a F.zero) (Fold.total k X n (λ j → a (F.suc j)))
  ∙ cong (multiply k Y (lift-map (suc k) f .fst (a F.zero))) (map-fold k f n (λ j → a (F.suc j)))

module Product {n : ℕ} (X : F.Fin n → Pointed₀) (hom : (i : F.Fin n) → isHomogeneous (X i)) (k : ℕ) where
  module P = Cup.Product X
  module E = Coords.H X hom
  K = suc k
  part : typ (Loops K P.P) → F.Fin n → typ (Loops K P.P)
  part h i = lift-map K (Cup.axis X i) .fst (Coords.read X K h i)
  reconstruct : (h : typ (Loops K P.P)) → Fold.total k P.P n (part h) ≡ h
  reconstruct h = isoFunInjective (equivToIso (Coords.read X K , Coords.coordinates X K))
    (Fold.total k P.P n (part h)) h (funExt λ i → map-fold k (P.projection i) n (part h)
      ∙ Fold.sparse k (X i) i _ (λ j neq → E.off K j i neq (Coords.read X K h j)) ∙ E.on K i (Coords.read X K h i))

module Mapping {n : ℕ} (X : F.Fin n → Pointed₀) (hom : (i : F.Fin n) → isHomogeneous (X i)) (Y : Pointed₀)
  (f : Cup.Product.P X →∙ Y) (c : (i : F.Fin n) → X i →∙ Y)
  (axis : (i : F.Fin n) → f ∘∙ Cup.axis X i ≡ c i) where
  abstract
    applied : (k : ℕ) (h : typ (Loops (suc k) (Cup.Product.P X))) → lift-map (suc k) f .fst h ≡
      Fold.total k Y n (λ i → lift-map (suc k) (c i) .fst (Coords.read X (suc k) h i))
    applied k h = cong (lift-map (suc k) f .fst) (sym (Product.reconstruct X hom k h))
      ∙ map-fold k f n (Product.part X hom k h)
      ∙ cong (Fold.total k Y n) (funExt λ i → cong (λ g → g .fst (Coords.read X (suc k) h i))
        (sym (lift-map-comp (suc k) f (Cup.axis X i)) ∙ cong (lift-map (suc k)) (axis i)))
