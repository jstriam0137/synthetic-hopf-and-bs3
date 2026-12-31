{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenUpperParity where

-- The failure of W₁₉ to desuspend four times forces an odd
-- H₁₆ reading on every threefold desuspension. This makes its
-- parity independent of all choices, even away from W₁₉.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq)
open import Cubical.Data.Sum as Sum using ()
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StableStems.Third using (third-stem)
open import StableStems.Range using (module Stem)
open import BinaryFlagChart using (Bit)
import TwelfthTen
open TwelfthTen.Division using (module Exchange)
open import EighteenUpperColumns
open import EighteenRimDouble using (H₁₆; E₁₅; wν; twice; killed; module J)
import EvenHopfCorrection
import DetectedDescent
import InvolutionQuotient
import SquareOrder
import NineteenNotFourth as W
open IsGroupHom

module P = EvenHopfCorrection.At (π'-comm 30 {A = S₊∙ 29}) 23 11 (third-stem 24) refl
module L = P.L
module R = P.For E₁₆ H₁₆ wν killed twice
module D = Exchange H₁₆ E₁₆ using (subtract)
h = compGroupHom H₁₆ P.parity

abstract
  live : ¬ (L.involution ≡ 1π' 32)
  live p = snotz (L.C.detect 12 p)

  even : (x : fst A₁₆) → isInKer h x → isInIm (compGroupHom E₁₅ E₁₆) (fst E₁₆ x)
  even x p = T.rec T.squash₁ (λ { (v , t , q) →
    let u , z , a = D.subtract x v q t
    in T.map (λ { (y , c) → y , cong (fst E₁₆) c ∙ a }) (J.exact u z) })
    (R.correct (fst H₁₆ x) (cong fst p))

  reads : (x : fst A₁₆) → fst rise x ≡ w → fst h x ≡ L.marked
  reads x q = Sum.rec (λ p → Empty.rec (T.rec Empty.isProp⊥
    (λ { (y , t) → W.blocked y (cong (fst from-seventeen) t ∙ q) }) (even x p)))
    (λ z → z) (L.cases (fst h x))

module Parity = DetectedDescent.Along rise h onto w L.marked reads
parity = Parity.hom

module Split = InvolutionQuotient.At E₁₉ parity Nineteen.suspension-onto w L.marked L.cases
  (λ p → live (cong fst p)) Parity.value Nineteen.square-suspends-to-zero
  (SquareOrder.OddSquare.On.twice 16 162 refl) Nineteen.kernel→multiple

line = L.chart live
Stable = Stem.G 18 0
chart : GroupEquiv (DirProd Bit Stable) A₁₉
chart = compGroupEquiv (GroupEquivDirProd line idGroupEquiv) (invGroupEquiv Split.equiv)

abstract
  suspends : (v : fst Bit) (y : fst Stable) → fst E₁₉ (fst (fst chart) (v , y)) ≡ y
  suspends v y = cong snd (secEq (fst Split.equiv) (fst (fst line) v , y))

  coordinate : (v : fst Bit) (y : fst Stable) → fst parity (fst (fst chart) (v , y)) ≡ fst (fst line) v
  coordinate v y = cong fst (secEq (fst Split.equiv) (fst (fst line) v , y))

  square : fst (fst chart) (fone , 1π' 38) ≡ w
  square = cong (Cubical.Foundations.Equiv.invEq (fst Split.equiv))
    (≡-× (L.value ∙ sym Parity.value) (sym Nineteen.square-suspends-to-zero)) ∙ retEq (fst Split.equiv) w
