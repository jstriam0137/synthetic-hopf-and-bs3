{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.SecondClassKernel where

-- Full path-fibration kernel data for degree-two classes.  The central
-- action is obtained by identity induction along the path in the target;
-- its naturality is a genuine square, with no uniqueness-of-path axiom.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fib
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.BS3.Cellular.FiberCoordinates using (coordinate-fiber)

path-lifts : {ℓB ℓP : Level} {B : Type ℓB} (P : B → Type ℓP)
  {x y : B} (s : P x) (t : P y) (p : x ≡ y)
  → PathP (λ i → P (p i)) s t
    ≃ fiber (cong {x = x , s} {y = y , t} (fst {B = P})) p
path-lifts P {x} {y} s t p = compEquiv
  (invEquiv (Fib.fiberEquiv (λ q → PathP (λ i → P (q i)) s t) p))
  (coordinate-fiber fst (cong fst) (isoToEquiv ΣPathIsoPathΣ)
    (idEquiv (x ≡ y)) (λ _ → refl) p)

module Pullback {ℓB ℓZ : Level} {B : Type ℓB} {Z : Type ℓZ}
  (f : B → Z) (b : B) where
  P : B → Type ℓZ
  P x = f b ≡ f x
  E = Σ B P
  point : E
  point = b , refl
  Double = Path (f b ≡ f b) refl refl
  vertical : Double → point ≡ point
  vertical k = cong (b ,_) k
  vertical-kernel : Double ≃ fiber (cong {x = point} {y = point} (fst {B = P})) refl
  vertical-kernel = path-lifts P refl refl refl
  vertical-formula : (k : Double) → vertical k ≡ vertical-kernel .fst k .fst
  vertical-formula k = refl
  vertical-product : (k l : Double) → vertical (k ∙ l) ≡ vertical k ∙ vertical l
  vertical-product = cong-∙ (b ,_)
  kernel-element : (u : point ≡ point) → cong fst u ≡ refl
    → Σ[ k ∈ Double ] vertical k ≡ u
  kernel-element u over = invEq vertical-kernel (u , over) ,
    vertical-formula _ ∙ cong fst (secEq vertical-kernel (u , over))

  private
    along : (k : Double) {z : Z} (p : f b ≡ z) → p ≡ p
    along k p = J (λ z p → p ≡ p) k p
    action : Double → (x : E) → x ≡ x
    action k (x , p) = cong (x ,_) (along k p)
    at-point : (k : Double) → action k point ≡ vertical k
    at-point k = cong (cong (b ,_)) (JRefl (λ z p → p ≡ p) k)

  central : (k : Double) (u : point ≡ point) → vertical k ∙ u ≡ u ∙ vertical k
  central k u = cong (_∙ u) (sym (at-point k))
    ∙ homotopyNatural (action k) u ∙ cong (u ∙_) (at-point k)

  lifts : isConnected 3 Z → (l : b ≡ b)
    → PT.∥ fiber (cong {x = point} {y = point} (fst {B = P})) l ∥₁
  lifts connected l = Tr.rec PT.squash₁
    (λ q → PT.∣ path-lifts P refl refl l .fst (toPathP q) ∣₁)
    (isConnectedPath 1 (isConnectedPath 2 connected (f b) (f b))
      (subst P l refl) refl .fst)
