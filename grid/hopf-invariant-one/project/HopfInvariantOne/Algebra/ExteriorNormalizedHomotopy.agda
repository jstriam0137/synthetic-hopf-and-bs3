{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedHomotopy where

-- The reduced bar homotopy moves the nonempty part of the external
-- coefficient into the first bar slot. It is an actual additive map,
-- constructed using the proved squarefree basis of the coefficient
-- ring. Its formulas include zero products and the unit coefficient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (isSetBool; true≢false; false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorNormalizedComplex as Complex

module Construction (n : ℕ) where
  module C = Complex.Construction n
  module N = C.N
  private
    R = N.P.R
    module RS = RingStr (R .snd)
    module S = Selection.Construction (Squarefree.Mask n) (λ _ → AC.Scalars)
    module T (q : ℕ) = Selection.Construction (N.Word q) (λ _ → E.Coefficient n)
    module G (q : ℕ) = AbGroupStr (N.At.Group q .snd)

    unitCoefficient : AbGroupHom AC.Scalars (E.Coefficient n)
    unitCoefficient = Augmentation.ring-unit n .fst , makeIsGroupHom
      (IsCommRingHom.pres+ (Augmentation.ring-unit n .snd))

    maskAt : (q : ℕ) (w : N.Word q) (m : Squarefree.Mask n) (b : Bool)
      → Product.isEmpty n m ≡ b → AbGroupHom AC.Scalars (N.At.Group (suc q))
    maskAt q w m false same = compGroupHom unitCoefficient (N.At.inclusion (suc q) ((m , same) , w))
    maskAt q w m true same = trivGroupHom

    onMask : (q : ℕ) (w : N.Word q) (m : Squarefree.Mask n)
      → AbGroupHom AC.Scalars (N.At.Group (suc q))
    onMask q w m = maskAt q w m (Product.isEmpty n m) refl

    fromBasis : (q : ℕ) (w : N.Word q) → AbGroupHom S.Total (N.At.Group (suc q))
    fromBasis q w = UP.⊕HIT→H-hom (Squarefree.Mask n) S.Carrier S.structure
      (N.At.Group (suc q)) (onMask q w)

    component : (q : ℕ) (w : N.Word q) → AbGroupHom (E.Coefficient n) (N.At.Group (suc q))
    component q w = compGroupHom (Squarefree.encode n) (fromBasis q w)

  homotopy : (q : ℕ) → AbGroupHom (N.At.Group q) (N.At.Group (suc q))
  homotopy q = UP.⊕HIT→H-hom (N.Word q) (T.Carrier q) (T.structure q)
    (N.At.Group (suc q)) (component q)

  private
    mask-formula : (q : ℕ) (w : N.Word q) (m : Squarefree.Mask n)
      → homotopy q .fst (N.At.inclusion q w .fst (Squarefree.monomial n m))
        ≡ onMask q w m .fst true
    mask-formula q w m = cong (fromBasis q w .fst) (Squarefree.encode-basis n m true)

    nonempty-mask : (q : ℕ) (w : N.Word q) (a : Product.Nonempty n)
      → onMask q w (a .fst) .fst true ≡ N.At.generator (suc q) (a , w)
    nonempty-mask q w (m , nonempty) = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) (same : Product.isEmpty n m ≡ b)
        → maskAt q w m b same .fst true ≡ N.At.generator (suc q) ((m , nonempty) , w)
      cases false same = cong (N.At.inclusion (suc q) ((m , same) , w) .fst)
        (IsCommRingHom.pres1 (Augmentation.ring-unit n .snd))
        ∙ cong (λ p → N.At.generator (suc q) ((m , p) , w)) (isSetBool _ _ same nonempty)
      cases true same = Empty.rec (true≢false (sym same ∙ nonempty))

    empty-mask : (q : ℕ) (w : N.Word q) (m : Squarefree.Mask n)
      → Product.isEmpty n m ≡ true → onMask q w m .fst true ≡ G.0g (suc q)
    empty-mask q w m emptyProof = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) (same : Product.isEmpty n m ≡ b)
        → maskAt q w m b same .fst true ≡ G.0g (suc q)
      cases false same = Empty.rec (false≢true (sym same ∙ emptyProof))
      cases true same = refl

    empty-isEmpty : (k : ℕ) → Product.isEmpty k (Squarefree.emptyMask k) ≡ true
    empty-isEmpty zero = refl
    empty-isEmpty (suc k) = empty-isEmpty k

  on-nonempty : (q : ℕ) (w : N.Word q) (a : Product.Nonempty n)
    → homotopy q .fst (N.At.inclusion q w .fst (Squarefree.monomial n (a .fst)))
      ≡ N.At.generator (suc q) (a , w)
  on-nonempty q w a = mask-formula q w (a .fst) ∙ nonempty-mask q w a

  on-unit : (q : ℕ) (w : N.Word q)
    → homotopy q .fst (N.At.generator q w) ≡ G.0g (suc q)
  on-unit q w = cong (λ r → homotopy q .fst (N.At.inclusion q w .fst r))
    (sym (Product.empty-monomial n)) ∙ mask-formula q w (Squarefree.emptyMask n)
    ∙ empty-mask q w (Squarefree.emptyMask n) (empty-isEmpty n)

  on-maybe-unit : (q : ℕ) (m : Maybe (N.Word q))
    → homotopy q .fst (C.basisValue q m) ≡ G.0g (suc q)
  on-maybe-unit q nothing = IsGroupHom.pres1 (homotopy q .snd)
  on-maybe-unit q (just w) = on-unit q w

  on-maybe-nonempty : (q : ℕ) (a : Product.Nonempty n) (m : Maybe (N.Word q))
    → homotopy q .fst (N.At.scalar q (Squarefree.monomial n (a .fst)) .fst (C.basisValue q m))
      ≡ C.basisValue (suc q) (C.F.prefix q a m)
  on-maybe-nonempty q a nothing = cong (homotopy q .fst)
    (IsGroupHom.pres1 (N.At.scalar q (Squarefree.monomial n (a .fst)) .snd))
    ∙ IsGroupHom.pres1 (homotopy q .snd)
  on-maybe-nonempty q a (just w) = cong (homotopy q .fst)
    (FM.Construction.scalar-generator R (N.Word q) w (Squarefree.monomial n (a .fst))) ∙ on-nonempty q w a

  private
    coefficient-value : (q : ℕ) (w : N.Word q) (m : Maybe (Product.Nonempty n))
      → homotopy q .fst (N.At.inclusion q w .fst (C.F.coefficient m))
        ≡ C.basisValue (suc q) (C.F.attach q m w)
    coefficient-value q w nothing = IsGroupHom.pres1
      (compGroupHom (N.At.inclusion q w) (homotopy q) .snd)
    coefficient-value q w (just a) = on-nonempty q w a

  on-product : (q : ℕ) (w : N.Word q) (a b : Product.Nonempty n)
    → homotopy q .fst (N.At.inclusion q w .fst
        (RS._·_ (Squarefree.monomial n (a .fst)) (Squarefree.monomial n (b .fst))))
      ≡ C.basisValue (suc q) (C.F.attach q (C.F.combine a b) w)
  on-product q w a b = cong (λ r → homotopy q .fst (N.At.inclusion q w .fst r))
    (C.F.combine-value a b) ∙ coefficient-value q w (C.F.combine a b)
