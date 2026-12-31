{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleTranspose where

-- Swapping two disjoint pairs of loop coordinates acts by the identity
-- up to a homotopy that is constant on the specified faces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Path using (sym≡flipSquare; sym≡cong-sym)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)

module At (X : Pointed₀) where
  Y = Ω (Ω (Ω (Ω X)))
  Z = typ Y
  e = pt Y

  pair : Z → Z
  pair a i j k l = a j i l k

  private
    interchange : (a : Z) → pair a ≡ a
    interchange a = sym (sym≡flipSquare b)
      ∙ (λ t i j k l → sym≡cong-sym c t i k j l)
      ∙ (λ t i j k l → sym≡flipSquare d t k l i j)
      where
      b c d : Z
      b i j k l = a i j l k
      c i j k l = a i k l j
      d i j k l = a k l j i

    abstract
      permute : Path (Y →∙ Y) (pair , refl) (idfun Z , refl)
      permute = →∙Homogeneous≡ (isHomogeneousPath _ e) (funExt interchange)

  relative : (φ : I) → Z [ φ ↦ (λ _ → e) ] → I → Z
  relative φ a i = hcomp (λ k → λ
    { (φ = i1) → snd (permute i) k
    ; (i = i0) → pair (outS a)
    ; (i = i1) → outS a }) (fst (permute i) (outS a))
