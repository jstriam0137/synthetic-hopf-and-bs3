{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FullKernelCover where

-- A finite family fills the product of the image bound and the
-- kernel bound. Translating one kernel cover per occupied coset
-- gives a saturated image, so the kernel cover is injective.
-- Neither the ambient group nor its quotient needs decidable equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Fin.Properties using (isSetFin)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (Bound; Labels; ImageBound)
open import StemThree.BoundTransfers using (fin-bound)
open import FiniteKernelLift using (Family)
import FullFiniteImage as I
import LabelDifferences
open IsGroupHom

module At {G H D : Group₀} (f : GroupHom G H) (g : GroupHom G D)
  (mono : {x y : fst G} → fst g x ≡ fst g y → x ≡ y)
  (m n : ℕ) (u : Family (suc m · n) (fst G)) (image : ImageBound (suc m) (fst f))
  {K : Type₀} (d : K → fst D) (set : isSet K) (small : Bound n K)
  (cover : (x : fst G) → isInKer f x → T.∥ Σ[ k ∈ K ] d k ≡ fst g x ∥₁) where
  private
    module A = GroupStr (snd G)
    module C = GroupStr (snd D)
    l = suc m · n
    a = fst u
    module By (s : Labels (suc m) (fst f ∘ a)) where
      open LabelDifferences.At.By f a s using (rep; tag; diff)
      X = Fin (suc m) × K
      table : X → fst D
      table (i , k) = d k C.· fst g (rep i)
      values : Family l (fst D)
      values = fst g ∘ a , λ t → snd u (mono t)

      abstract
        hits : (i : Fin l) → T.∥ Σ[ z ∈ X ] table z ≡ fst values i ∥₁
        hits i = T.map (λ { (k , p) → (tag i , k) ,
          cong (C._· fst g (rep (tag i))) p ∙ sym (pres· (snd g) _ _)
          ∙ cong (fst g) (move (a i) (rep (tag i))) }) (cover _ (snd (diff i)))
          where
          move : (x y : fst G) → (x A.· A.inv y) A.· y ≡ x
          move x y = sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL y) ∙ A.·IdR x

      module R = I.At table (isSet× isSetFin set) (I.product (fin-bound (suc m)) small) values hits
      abstract
        injective : (x y : K) → d x ≡ d y → x ≡ y
        injective x y p = cong snd (R.injective (fzero , x) (fzero , y) (cong (C._· fst g (rep fzero)) p))

  abstract
    injective : (x y : K) → d x ≡ d y → x ≡ y
    injective x y p = T.rec (set _ _) (λ s → By.injective s x y p) (image l a)
