{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43TestTranslation where

-- Carry the row along a translation whose first square vanishes.
-- Compare the resulting path to the translation itself after
-- restriction. Subtract the value at zero to ensure coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import PointwiseAdem using (add; E)
open import R43SecondarySquare using (row)
import EMTestFibre

Z = E 53 × E 54
eval : Z → E 60
eval p = row (fst p) (snd p)
shift : Z → E 54 → Z
shift p d = fst p , add 54 (snd p) d
step : (p : Z) (d : E 54) → d ≡ 0ₖ 54 → shift p d ≡ p
step p d q = cong (shift p) q ∙ cong (fst p ,_) (rUnitₖ {G = ℤ/2} 54 (snd p))
sq = Sq⁺ 54 1

private
  read : E 53 → E 55 → E 60
  read x y = add 60 (Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x)))
    (add 60 (Sq⁺ 55 5 y) (Sq⁺ 53 7 x))
  update : (p : Z) (d : E 54) → sq d ≡ sq (0ₖ 54) →
    sq (add 54 (snd p) d) ≡ sq (add 54 (snd p) (0ₖ 54))
  update p d h = Sq⁺-additive 54 1 (snd p) d ∙ cong (add 55 (sq (snd p))) h
    ∙ sym (Sq⁺-additive 54 1 (snd p) (0ₖ 54))

follow : (p : Z) (d : E 54) → sq d ≡ sq (0ₖ 54) → eval (shift p d) ≡ eval p
follow p d h = cong (read (fst p)) (update p d h)
  ∙ cong eval (cong (fst p ,_) (rUnitₖ {G = ℤ/2} 54 (snd p)))

private
  abstract
    right : {B : Type} {x y : B} (p : x ≡ y) → p ∙ refl ∙ sym p ≡ refl
    right p = cong (p ∙_) (sym (lUnit (sym p))) ∙ rCancel p

    at-zero : (p : Z) → update p (0ₖ 54) refl ≡ refl
    at-zero p = right (Sq⁺-additive 54 1 (snd p) (0ₖ 54))

abstract
  natural : (p : Z) (d : E 54) (q : d ≡ 0ₖ 54) → follow p d (cong sq q) ≡ cong eval (step p d q)
  natural p d q = J (λ x r → follow p x (cong sq (sym r)) ≡ cong eval (step p x (sym r)))
    (let l = cong (fst p ,_) (rUnitₖ {G = ℤ/2} 54 (snd p)) in
    cong (λ j → cong (read (fst p)) j ∙ cong eval l) (at-zero p)
      ∙ sym (lUnit (cong eval l)) ∙ cong (cong eval) (lUnit l)) (sym q)

module On {X Y : Pointed₀} (r : Y →∙ X) where
  module A = EMTestFibre.On 58 r eval using (Map; Move; lift-move)
  open A public using (Map; Move)
  adjust : Map → (typ X → E 54) → Map
  adjust a d x = shift (a x) (d x)

  abstract
    move : (a : Map) (d : typ X → E 54) (h : (x : typ X) → sq (d x) ≡ sq (0ₖ 54))
      (s : (y : typ Y) → d (fst r y) ≡ 0ₖ 54) →
      ((y : typ Y) → h (fst r y) ≡ cong sq (s y)) → Move (adjust a d) a
    move a d h s e = A.lift-move (adjust a d) a (λ x → follow (a x) (d x) (h x))
      (λ y → step (a (fst r y)) (d (fst r y)) (s y))
      (λ y → cong (follow (a (fst r y)) (d (fst r y))) (e y) ∙ natural _ _ (s y))
