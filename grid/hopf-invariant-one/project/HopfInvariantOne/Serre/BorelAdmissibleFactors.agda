{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelAdmissibleFactors where

-- One concrete finite Borel model realizing, simultaneously up to D,
-- the actual left-axis simple-system monomials for the K_(k+1) induction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.AdmissibleSimpleSystem as Simple
import HopfInvariantOne.Algebra.AdmissibleBinaryWindow as Window
import HopfInvariantOne.Algebra.SquarefreeRectangles as R
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.FiniteSumRectangle as Sum
import HopfInvariantOne.Algebra.DirectSumEquivalences as Re
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin; sumFin-cong)
import HopfInvariantOne.Serre.BorelFiniteCoordinates as Coordinate
import HopfInvariantOne.Serre.BorelTensorBasis as Base
import HopfInvariantOne.Serre.BorelModelBasis as Model
open Coordinate using (bit)

bit-weight : ∀ b shift cost (mask : Bits.Mask b)
  → sumFin b (λ j → bit (R.lookup b mask j) (twoPower (F.toℕ j + shift) · cost)) ≡ Bits.sumPowersFrom shift mask · cost
bit-weight zero shift cost tt = refl
bit-weight (suc b) shift cost (h , mask) = cong (bit h (twoPower shift · cost) +_)
  (sumFin-cong b _ _ (λ j → cong (λ a → bit (R.lookup b mask j) (twoPower a · cost)) (sym (+-suc (F.toℕ j) shift)))
   ∙ bit-weight b (suc shift) cost mask) ∙ end h
  where
  end : ∀ h → bit h (twoPower shift · cost) + Bits.sumPowersFrom (suc shift) mask · cost
    ≡ Bits.sumPowersFrom shift (h , mask) · cost
  end false = refl
  end true = ·-distribʳ (twoPower shift) (Bits.sumPowersFrom (suc shift) mask) cost

module At (k D : ℕ) where
  n = suc k
  module S = Simple.At n D zero-<suc
  module B = S.B
  module G = R.Rectangle B.C.size D
  count = B.C.size · D
  index = G.indices
  label : F.Fin count → Words.Limited n
  label h = S.word (invEq index h)
  offset : F.Fin count → ℕ
  offset i = k + Words.degree (label i .fst)
  factors = Coordinate.list count offset
  module Ax = Coordinate.At count offset
  module MB = Model.At 0 factors
  coords = compEquiv G.equivalence (R.functionEquivalence count)
  fibre-degree : ∀ rows → Coordinate.squarefree-weight count offset (coords .fst rows) ≡ B.weight rows
  fibre-degree rows = sym (Sum.Rectangle.flatten index f)
    ∙ sumFin-cong B.C.size _ _ (λ i → sumFin-cong D _ _ (term i) ∙ bit-weight D 0 (B.C.cost (B.C.label i)) (rows i))
    where
    f : F.Fin count → ℕ
    f h = bit (coords .fst rows h) (suc (offset h))
    term : ∀ i j → f (index .fst (i , j)) ≡ bit (R.lookup D (rows i) j) (twoPower (F.toℕ j + 0) · B.C.cost (B.C.label i))
    term i j = cong₂ bit (G.lookup-pack rows i j) (cong (λ z → n + Words.degree (S.word z .fst)) (retEq index (i , j))
      ∙ S.word-weight i j ∙ cong (λ a → twoPower a · B.C.cost (B.C.label i)) (sym (+-zero (F.toℕ j))))
  module Fiber (q : ℕ) (bound : q ≤ D) where
    module Q = Window.At.In n D zero-<suc q bound
    slice-iso : Iso Q.Slices (Ax.Left q)
    Iso.fun slice-iso (rows , e) = coords .fst rows , fibre-degree rows ∙ e
    Iso.inv slice-iso (a , e) = invEq coords a , sym (fibre-degree (invEq coords a))
      ∙ cong (Coordinate.squarefree-weight count offset) (secEq coords a) ∙ e
    Iso.sec slice-iso a = Σ≡Prop (λ _ → isSetℕ _ _) (secEq coords (a .fst))
    Iso.ret slice-iso a = Σ≡Prop (λ _ → isSetℕ _ _) (retEq coords (a .fst))
    from-polynomial : Q.Mons ≃ MB.Index (0 , q)
    from-polynomial = compEquiv (invEquiv Q.equivalence) (compEquiv (isoToEquiv slice-iso) (Ax.left-equiv q))
