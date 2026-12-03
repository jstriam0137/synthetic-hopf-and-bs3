{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedFaces where

-- Every internal tensor-bar face of a word of augmentation-ideal
-- squarefree factors is an actual reduced word, or zero. Adjacent
-- factors use the actual exterior product, and the last face is zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorNormalizedWords as Normal
import HopfInvariantOne.Algebra.ExteriorBarWords as Words

module Construction (n : ℕ) where
  module N = Normal.Construction n
  module W = Words.Construction n
  private
    module R = RingStr (N.P.R .snd)
    module F₂ = CommRingStr (BoolCR .snd)

  tensor : (q : ℕ) → N.Word q → W.B.Object q .fst
  tensor q w = W.tensor q (N.forget q w)

  value : (q : ℕ) → Maybe (N.Word q) → W.B.Object q .fst
  value q nothing = AbGroupStr.0g (W.B.Group q .snd)
  value q (just w) = tensor q w

  private
    combineAt : (a b : Product.Nonempty n) (m : Maybe (Squarefree.Mask n))
      → Product.product n (a .fst) (b .fst) ≡ m → Maybe (Product.Nonempty n)
    combineAt a b nothing same = nothing
    combineAt a b (just m) same = just (m , Product.nonempty-product n (a .fst) (b .fst) m (a .snd) same)

  combine : Product.Nonempty n → Product.Nonempty n → Maybe (Product.Nonempty n)
  combine a b = combineAt a b (Product.product n (a .fst) (b .fst)) refl

  coefficient : Maybe (Product.Nonempty n) → N.P.R .fst
  coefficient nothing = R.0r
  coefficient (just a) = Squarefree.monomial n (a .fst)

  combine-value : (a b : Product.Nonempty n)
    → R._·_ (Squarefree.monomial n (a .fst)) (Squarefree.monomial n (b .fst))
      ≡ coefficient (combine a b)
  combine-value a b = cases (Product.product n (a .fst) (b .fst)) refl
    where
    cases : (m : Maybe (Squarefree.Mask n)) (same : Product.product n (a .fst) (b .fst) ≡ m)
      → R._·_ (Squarefree.monomial n (a .fst)) (Squarefree.monomial n (b .fst)) ≡ coefficient (combineAt a b m same)
    cases nothing same = Product.product-value n (a .fst) (b .fst) ∙ cong (Product.value n) same
    cases (just m) same = Product.product-value n (a .fst) (b .fst) ∙ cong (Product.value n) same

  attach : (q : ℕ) → Maybe (Product.Nonempty n) → N.Word q → Maybe (N.Word (suc q))
  attach q nothing w = nothing
  attach q (just a) w = just (a , w)

  prefix : (q : ℕ) → Product.Nonempty n → Maybe (N.Word q) → Maybe (N.Word (suc q))
  prefix q a nothing = nothing
  prefix q a (just w) = just (a , w)

  private
    attach-value : (q : ℕ) (m : Maybe (Product.Nonempty n)) (w : N.Word q)
      → value (suc q) (attach q m w)
        ≡ _⊗_ {AGr = E.Coefficient n} {BGr = W.B.Group q} (coefficient m) (tensor q w)
    attach-value q nothing w = sym (⊗AnnihilL {AGr = E.Coefficient n} {BGr = W.B.Group q} (tensor q w))
    attach-value q (just a) w = refl

    prefix-value : (q : ℕ) (a : Product.Nonempty n) (m : Maybe (N.Word q))
      → value (suc q) (prefix q a m)
        ≡ _⊗_ {AGr = E.Coefficient n} {BGr = W.B.Group q} (Squarefree.monomial n (a .fst)) (value q m)
    prefix-value q a nothing = sym (⊗AnnihilR {AGr = E.Coefficient n} {BGr = W.B.Group q}
      (Squarefree.monomial n (a .fst)))
    prefix-value q a (just w) = refl

  tailFace : (q : ℕ) → Fin.Fin (suc q) → N.Word (suc q) → Maybe (N.Word q)
  tailFace zero Fin.zero w = nothing
  tailFace zero (Fin.suc ()) w
  tailFace (suc q) Fin.zero (a , b , w) = attach q (combine a b) w
  tailFace (suc q) (Fin.suc i) (a , w) = prefix q a (tailFace q i w)

  face-value : (q : ℕ) (i : Fin.Fin (suc q)) (w : N.Word (suc q))
    → W.B.face q i .fst (tensor (suc q) w) ≡ value q (tailFace q i w)
  face-value zero Fin.zero (a , tt) = cong (λ b → F₂._·_ b true)
    (Product.augmentation-monomial n (a .fst) ∙ a .snd)
  face-value zero (Fin.suc ()) w
  face-value (suc q) Fin.zero (a , b , w) = cong
    (λ r → _⊗_ {AGr = E.Coefficient n} {BGr = W.B.Group q} r (tensor q w)) (combine-value a b)
    ∙ sym (attach-value q (combine a b) w)
  face-value (suc q) (Fin.suc i) (a , w) = cong
    (λ x → _⊗_ {AGr = E.Coefficient n} {BGr = W.B.Group q} (Squarefree.monomial n (a .fst)) x)
    (face-value q i w) ∙ sym (prefix-value q a (tailFace q i w))
