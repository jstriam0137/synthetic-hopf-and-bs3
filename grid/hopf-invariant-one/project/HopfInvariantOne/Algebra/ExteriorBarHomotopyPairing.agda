{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarHomotopyPairing where

-- Pairing an atomic word cochain with the actual normalized bar
-- homotopy extracts the first primitive coefficient. In particular,
-- moving an exterior generator into the bar slot gives the exact
-- Kronecker rule on every free-module element, not only on basis words.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorCoefficientBasis as Basis
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Primitive
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Cochains

module Construction (n : ℕ) where
  module W = Cochains.Construction n
  module N = W.N
  module H = W.Res.H
  private
    module RS = CommRingStr (E.Ring n .snd)
    module BS = CommRingStr (BoolCR .snd)
    module BT = RingTheory (CommRing→Ring BoolCR)

    rightScale leftScale : Bool → AbGroupHom AC.Scalars AC.Scalars
    rightScale b = (λ a → BS._·_ a b) , makeIsGroupHom (λ a c → BS.·DistL+ a c b)
    leftScale b = BS._·_ b , makeIsGroupHom (BS.·DistR+ b)

  additive : (q : ℕ) (w : W.Word q) → AbGroupHom (N.At.Group q) AC.Scalars
  additive q w = FM.Maps.underlying W.Res.R {M = N.At.Free q} {N = W.Res.K} (W.cochain q w)

  homotopy-coefficient : (q : ℕ) (i : Fin.Fin n) (w : W.Word q) (v : N.Word q) (r : W.Res.R .fst)
    → W.cochain (suc q) (i , w) .fst (H.homotopy q .fst (N.At.inclusion q v .fst r))
      ≡ BS._·_ (Primitive.linear n i .fst r) (W.value q w v)
  homotopy-coefficient q i w v = Basis.Construction.agreement n AC.Scalars left right basis
    where
    left right : AbGroupHom (E.Coefficient n) AC.Scalars
    left = compGroupHom (compGroupHom (N.At.inclusion q v) (H.homotopy q)) (additive (suc q) (i , w))
    right = compGroupHom (Primitive.linear n i) (rightScale (W.value q w v))

    unit : left .fst RS.1r ≡ right .fst RS.1r
    unit = cong (W.cochain (suc q) (i , w) .fst) (H.on-unit q v)
      ∙ IsLeftModuleHom.pres0 (W.cochain (suc q) (i , w) .snd)
      ∙ sym (cong (λ b → BS._·_ b (W.value q w v)) (Primitive.linear-unit n i)
        ∙ BT.0LeftAnnihilates (W.value q w v))

    basis : (m : Squarefree.Mask n) → left .fst (Squarefree.monomial n m) ≡ right .fst (Squarefree.monomial n m)
    basis m = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) → Product.isEmpty n m ≡ b
        → left .fst (Squarefree.monomial n m) ≡ right .fst (Squarefree.monomial n m)
      cases false same = cong (W.cochain (suc q) (i , w) .fst) (H.on-nonempty q v (m , same))
        ∙ W.cochain-generator (suc q) (i , w) ((m , same) , v)
      cases true same = subst (λ r → left .fst r ≡ right .fst r)
        (sym (cong (Squarefree.monomial n) (Product.empty-characterization n m same) ∙ Product.empty-monomial n)) unit

  generator-homotopy : (q : ℕ) (i j : Fin.Fin n) (w : W.Word q) (x : N.At.Free q .fst)
    → W.cochain (suc q) (i , w) .fst
        (H.homotopy q .fst (N.At.scalar q (Primitive.generator n j) .fst x))
      ≡ BS._·_ (Primitive.same n i j) (W.cochain q w .fst x)
  generator-homotopy q i j w = Selection.Construction.hom-agreement (N.Word q) (λ _ → E.Coefficient n)
    AC.Scalars
    (compGroupHom (compGroupHom (N.At.scalar q (Primitive.generator n j)) (H.homotopy q)) (additive (suc q) (i , w)))
    (compGroupHom (additive q w) (leftScale (Primitive.same n i j)))
    (λ v r → homotopy-coefficient q i w v (RS._·_ (Primitive.generator n j) r)
      ∙ cong (λ b → BS._·_ b (W.value q w v)) (Primitive.generator-product n i j r)
      ∙ sym (BS.·Assoc (Primitive.same n i j) (Primitive.augmentation n .fst r) (W.value q w v)))

  ideal-homotopy : (q : ℕ) (i : Fin.Fin n) (w : W.Word q)
    (c : W.Res.R .fst) → Primitive.augmentation n .fst c ≡ false → (x : N.At.Free q .fst)
    → W.cochain (suc q) (i , w) .fst (H.homotopy q .fst (N.At.scalar q c .fst x))
      ≡ BS._·_ (Primitive.linear n i .fst c) (W.cochain q w .fst x)
  ideal-homotopy q i w c c-zero = Selection.Construction.hom-agreement (N.Word q) (λ _ → E.Coefficient n)
    AC.Scalars
    (compGroupHom (compGroupHom (N.At.scalar q c) (H.homotopy q)) (additive (suc q) (i , w)))
    (compGroupHom (additive q w) (leftScale (Primitive.linear n i .fst c))) basis
    where
    coefficient : (r : W.Res.R .fst)
      → Primitive.linear n i .fst (RS._·_ c r)
        ≡ BS._·_ (Primitive.linear n i .fst c) (Primitive.augmentation n .fst r)
    coefficient r = Primitive.derivation n i c r
      ∙ cong (λ b → BS._+_ b (BS._·_ (Primitive.linear n i .fst c) (Primitive.augmentation n .fst r)))
        (cong (λ b → BS._·_ b (Primitive.linear n i .fst r)) c-zero
          ∙ BT.0LeftAnnihilates (Primitive.linear n i .fst r))
      ∙ BS.+IdL (BS._·_ (Primitive.linear n i .fst c) (Primitive.augmentation n .fst r))

    basis : (v : N.Word q) (r : W.Res.R .fst)
      → W.cochain (suc q) (i , w) .fst
          (H.homotopy q .fst (N.At.scalar q c .fst (N.At.inclusion q v .fst r)))
        ≡ BS._·_ (Primitive.linear n i .fst c) (W.cochain q w .fst (N.At.inclusion q v .fst r))
    basis v r = homotopy-coefficient q i w v (RS._·_ c r)
      ∙ cong (λ b → BS._·_ b (W.value q w v)) (coefficient r)
      ∙ sym (BS.·Assoc (Primitive.linear n i .fst c) (Primitive.augmentation n .fst r) (W.value q w v))
