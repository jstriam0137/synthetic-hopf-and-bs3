{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSevenLower where

-- Lower bounds on S⁷ in stem 15, using the suspension kernel on S⁸
-- and a class of order 16 on S¹¹.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import EighthClassification using (C₂; Klein; eighth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import FifteenNineDescent
open import EightLetterBoundary using (P; kernel) renaming (A to B₈; E to E₈)
open import EightLetterPassage using (extension)
import EightLetterIndex
import OctonionicSplitting as Oct

B₇ = π'Gr 21 (S₊∙ 7)
A = Stem.G 8 5
e = Oct.splitting 21
back : GroupHom B₈ B₇
back = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
  (snd , makeIsGroupHom (λ _ _ → refl))

private
  module Bit = Chart 1 C₂ idGroupEquiv
  k = eighth-stem 5

  abstract
    plane : (v : fst Klein) → Period 2 Klein v
    plane (i , j) = ≡-× (Bit.period i) (Bit.period j)

abstract
  two : (x : fst A) → Period 2 A x
  two x = subst (Period 2 A) (secEq (fst k) x)
    (send {n = 2} (GroupEquiv→GroupHom k) _ (plane (invEq (fst k) x)))

  ker₈ : (x : fst B₈) → isInKer E₈ x → Period 2 B₈ x
  ker₈ x p = T.rec (S.squash₂ _ _) (λ { (v , t) →
    subst (Period 2 B₈) t (send {n = 2} P v (two v)) }) (kernel x p)

  carry : {X Y : Group₀} (f : GroupHom X Y) (small : (u : fst X) → isInKer f u → Period 2 X u)
    (n : ℕ) (x : fst X) → Period n Y (fst f x) → Period (2 · n) X x
  carry {X} f small n x p = multiply X x 2 n ∙ small _ (homPresℤ· f x (pos n) ∙ p)

  reflect : (x : fst B₈) → Period 4 B₇ (fst back x) → Period 4 B₈ x
  reflect x p = let v = invEq (fst e) x
      in subst (Period 4 B₈) (secEq (fst e) x)
        (send {n = 4} (GroupEquiv→GroupHom e) v (≡-×
          (multiply A (fst v) 2 2 ∙ cong (pos 2 ℤ[ A ]·_) (two (fst v)) ∙ rUnitℤ· A (pos 2)) p))

t = compGroupHom E₈ q
Goal = T.∥ Σ[ x ∈ fst B₇ ] (¬ Period 4 B₇ x) × Period 64 B₇ x ∥₁

abstract
  lower : (x : fst B₈) → ¬ Period 4 B₁₁ (fst t x) → Period 8 B₁₁ (fst t x) → Goal
  lower x nz p = T.∣ fst back x , (λ r → nz (send {n = 4} t x (reflect x r))) ,
    send {n = 64} back x (carry E₈ ker₈ 32 x
      (carry E₉ ker₉ 16 (fst E₈ x) (carry E₁₀ ker₁₀ 8 (fst E₉ (fst E₈ x)) p))) ∣₁

  twice : Live → (v : fst B₁₁) → isInIm t (pos 2 ℤ[ B₁₁ ]· v)
  twice live v = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁ (λ { (u , z) →
    T.map (λ { (x , r) → x , cong (fst q) r ∙ homPresℤ· q u (pos 2) ∙ cong (pos 2 ℤ[ B₁₁ ]·_) z })
      (EightLetterIndex.At.twice h p u) }) (onto live v) }) extension

  from-long : Live → (v : fst B₁₁) → ¬ Period 8 B₁₁ v → Period 16 B₁₁ v → Goal
  from-long live v nz p = T.rec T.squash₁ (λ { (x , r) →
    lower x (λ u → nz (multiply B₁₁ v 4 2 ∙ cong (pos 4 ℤ[ B₁₁ ]·_) (sym r) ∙ u))
      (cong (pos 8 ℤ[ B₁₁ ]·_) r ∙ sym (multiply B₁₁ v 8 2) ∙ p) }) (twice live v)
