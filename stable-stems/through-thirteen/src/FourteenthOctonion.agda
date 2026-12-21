{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthOctonion where

-- The two summands in the octonionic fibration give an explicit
-- description of the image from S⁸. On the first summand the actual
-- suspension map takes the marked generator to σ². On the other
-- summand it is stabilization from S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import BS3OctonionicProjection using (projection)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
import MarkedSigmaSquare as Square
import OctonionicSplitting as Oct
import StemSeven.TorsionTransfer as Transfer
open import FourteenthDescent using (A₈; Stable; from-eight; doubles)
open IsGroupHom

A₇ = π'Gr 20 (S₊∙ 7)
from-seven = iterate 20 6 9
upper = Stem.G 7 6
post = π'∘∙Hom 21 projection
top = compGroupHom post from-eight
module C = Chart 239 upper (seventh-stem 6)
module G = GroupStr (snd Stable)
private
  e = fst (Oct.splitting 20)
  twice = Transfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 2

abstract
  mark : fst top C.generator ≡ Square.value
  mark = cong (fst top) (seventh-stem-at-one 6)
    ∙ Post.natural 21 14 7 projection 8 ∣ Square.Seven.projection 6 ∣₂
    ∙ Square.marked-product

  binary : (w : fst upper) → (fst top w ≡ G.1g) ⊎ (fst top w ≡ Square.value)
  binary w = subst Choices (cong (fst top) (C.generates w)) (step (fst (invEq (fst (seventh-stem 6)) w)))
    where
    Choices : fst Stable → Type₀
    Choices x = (x ≡ G.1g) ⊎ (x ≡ Square.value)
    step : (n : ℕ) → Choices (fst top (pos n ℤ[ upper ]· C.generator))
    step zero = inl (pres1 (snd top))
    step (suc n) = subst Choices (sym (pres· (snd top) C.generator (pos n ℤ[ upper ]· C.generator)))
      (Sum.rec (λ p → inr (cong₂ G._·_ mark p ∙ G.·IdR _))
        (λ q → inl (cong₂ G._·_ mark q ∙ cong (Square.value G.·_) (sym (G.·IdR _)) ∙ Square.twice-σ²))
        (step n))

  coordinates : (x : fst A₈) →
    fst from-eight x ≡ fst top (fst (invEq e x)) G.· fst from-seven (snd (invEq e x))
  coordinates x = cong (fst from-eight) (sym (secEq e x)
    ∙ Oct.formula 20 (fst (invEq e x)) (snd (invEq e x))) ∙ pres· (snd from-eight) _ _

Covered : fst Stable → Type₀
Covered x = Σ[ y ∈ fst A₇ ] ((x ≡ fst from-seven y) ⊎ (x ≡ Square.value G.· fst from-seven y))

abstract
  cover : (x : fst A₈) → Covered (fst from-eight x)
  cover x = snd (invEq e x) , Sum.rec
    (λ p → inl (coordinates x ∙ cong (G._· fst from-seven (snd (invEq e x))) p ∙ G.·IdL _))
    (λ p → inr (coordinates x ∙ cong (G._· fst from-seven (snd (invEq e x))) p))
    (binary (fst (invEq e x)))

  double-cover : (x : fst Stable) → T.∥ Covered (pos 2 ℤ[ Stable ]· x) ∥₁
  double-cover x = T.map (λ { (v , t) → subst Covered t (cover v) }) (doubles x)

  fourth : (x : fst Stable) → isInIm from-seven (pos 4 ℤ[ Stable ]· x)
  fourth x = T.map (λ { (v , t) →
    let a = fst (invEq e v)
        b = snd (invEq e v)
        z = Sum.rec (λ p → cong (fst twice) p ∙ pres1 (snd twice))
          (λ q → cong (fst twice) q ∙ Square.twice-σ²) (binary a)
    in pos 2 ℤ[ A₇ ]· b ,
      homPresℤ· from-seven b (pos 2) ∙ sym (G.·IdL _)
      ∙ cong (G._· fst twice (fst from-seven b)) (sym z)
      ∙ sym (pres· (snd twice) (fst top a) (fst from-seven b))
      ∙ cong (fst twice) (sym (coordinates v) ∙ t)
      ∙ sym (multiply Stable x 2 2) }) (doubles x)
