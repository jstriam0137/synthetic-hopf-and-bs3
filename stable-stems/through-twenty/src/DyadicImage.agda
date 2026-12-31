{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DyadicImage where

-- A sharp bound on an image and independent axes in the target
-- give coordinates on the image itself. No choices of preimages.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via)
open import DyadicPowers using (natural; size)
open import CyclicDyadicPair using (Independent; module Pair)

module At {G H : Group₀} (c : Comm H) (f : GroupHom G H) where
  image = imGroup f
  include : GroupHom image H
  include = fst , makeIsGroupHom (λ _ _ → refl)

  private
    path : {u v : fst image} → fst u ≡ fst v → u ≡ v
    path = Σ≡Prop (λ _ → T.squash₁)

    d : Comm image
    d u v = path (c (fst u) (fst v))

  abstract
    bound : {n : ℕ} → ImageBound n (fst f) → Bound n (fst image)
    bound b l g = T.map (λ { (k , h) → k , λ i j t → path (h i j t) })
      (image-via (fst include) (fst f) snd b l g)

    independent : (r s : ℕ) (u v : fst image) → Independent H r s (fst u) (fst v) →
      Independent image r s u v
    independent r s u v (a , b , j , k , t) =
      path (natural include (suc r) u ∙ a) ,
      path (natural include (suc s) v ∙ b) ,
      (λ p → j (sym (natural include r u) ∙ cong fst p)) ,
      (λ p → k (sym (natural include s v) ∙ cong fst p)) ,
      (λ p → t (sym (natural include r u) ∙ cong fst p ∙ natural include s v))

  module Axes (r s m n : ℕ) (a : size (suc r) ≡ 2 + m) (b : size (suc s) ≡ 2 + n)
    (u v : fst image) (proof : Independent H r s (fst u) (fst v))
    (small : ImageBound ((2 + m) · (2 + n)) (fst f)) where
    module A = Pair r s m n a b
    module W = A.With image d u v (independent r s u v proof)
    chart : GroupEquiv A.C image
    chart = W.chart (bound small)
    open W public using (first; second)
