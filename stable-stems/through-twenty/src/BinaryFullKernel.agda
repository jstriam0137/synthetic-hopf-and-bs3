{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryFullKernel where

-- When the order bound for the image and the size of a listed
-- kernel multiply to the number of known classes, none of the
-- kernel entries can coincide.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (isSetFin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (Period)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Image)
open import KernelLabels using (restricted)
import FullKernelCover
open IsGroupHom

module At {G H : Group₀} (c : Comm G) (f : GroupHom G H)
  (m n : ℕ) (u : Lower {G} (suc m · n) c) (bound : Image (suc m) c f) where
  private
    module A (r : ℕ) = Torsion G c (2 ^ r)
    i : (r : ℕ) → GroupHom (A.group r) G
    i r = fst , makeIsGroupHom (λ _ _ → refl)

  abstract
    injective : {K : Type₀} (d : K → fst G) (set : isSet K) → Bound n K →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → T.∥ Σ[ k ∈ K ] d k ≡ x ∥₁) →
      (x y : K) → d x ≡ d y → x ≡ y
    injective d set small cover x y t = T.rec (set _ _) (λ { (r , a) →
      FullKernelCover.At.injective (restricted c f r) (i r) (kerGroup≡ (A.scale r))
        m n a (bound r) d set small (λ z → cover r (fst z) (snd z)) x y t }) u

    list : (d : Fin n → fst G) →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → T.∥ Σ[ k ∈ Fin n ] d k ≡ x ∥₁) →
      (x y : Fin n) → d x ≡ d y → x ≡ y
    list d = injective d isSetFin (fin-bound n)

    monic : {K : Group₀} (d : GroupHom K G) → Bound n (fst K) →
      ((r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → isInIm d x) → isInjective d
    monic {K} d small cover x p =
      injective (fst d) (GroupStr.is-set (snd K)) small cover x _ (p ∙ sym (pres1 (snd d)))
