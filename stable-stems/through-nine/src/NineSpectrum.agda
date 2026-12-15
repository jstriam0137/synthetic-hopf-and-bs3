{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrum where

-- All factors below live in one object, the sphere spectrum through
-- degree nine. Product names list the outer factor first.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using (projection)
open import SpectrumCharts using (G; class; from-base; first; first-at-one)
open SpectrumCharts.Products using (image; zero-class)
open import SpectrumPairings using (module Pair; read; read-class)
open import HopfLiftDesuspension using (suspend-composite-at)
import LowProducts as P
import NuBar as N
import MarkedProducts as M
import EtaSigma
import NineSpectrumEta as A
import NineSpectrumToda as T

module ηη = Pair 3 4 (S₊∙ 4) (read 1 8 1) (read 1 8 1) (from-base 2 7)
module νν = Pair 9 12 (S₊∙ 8) (read 3 6 3) (read 3 6 5) (from-base 6 3)
module ησ = Pair 9 16 (S₊∙ 10) (read 1 8 7) (read 7 2 1) (from-base 8 1)
module ση = Pair 15 16 (S₊∙ 10) (read 7 2 1) (read 1 8 13) (from-base 8 1)

module EtaLeft = Pair 10 18 (S₊∙ 11) (read 1 8 8) (read 8 1 1) (from-base 9 0)
module EtaRight = Pair 17 18 (S₊∙ 11) (read 8 1 1) (read 1 8 15) (from-base 9 0)
module νν² = Pair 12 18 (S₊∙ 11) (read 3 6 6) (read 6 3 5) (from-base 9 0)
module ν²ν = Pair 15 18 (S₊∙ 11) (read 6 3 3) (read 3 6 11) (from-base 9 0)
module ση² = Pair 16 18 (S₊∙ 11) (read 7 2 2) (read 2 7 13) (from-base 9 0)
module η²σ = Pair 11 18 (S₊∙ 11) (read 2 7 7) (read 7 2 3) (from-base 9 0)

η = class 1 8 (P.η 0)
η² = class 2 7 (P.η² 0)
ν = class 3 6 (P.ν 0)
ν² = class 6 3 P.ν²
σ = class 7 2 (projection 0)
ν̄ = image 8 1 N.ν̄
σ·η = image 8 1 M.ση

-- The two decomposable classes in degree nine. Their definitions
-- are independent of any proposed presentation of the ninth stem.
ν³ σ·η² : fst (G 9 0)
ν³ = class 9 0 (P.ν 6 ∘∙ (P.ν 9 ∘∙ P.ν 12))
σ·η² = class 9 0 (projection 2 ∘∙ (P.η 15 ∘∙ P.η 16))

abstract
  η·η : ηη.product η η ≡ η²
  η·η = ηη.evaluate η η (P.η 1) (P.η 1)
    (read-class 1 8 1 (P.η 0)) (read-class 1 8 1 (P.η 0))
    ∙ cong (image 2 7) (P.η·η 0)

  ν·ν : νν.product ν ν ≡ ν²
  ν·ν = νν.evaluate ν ν (P.ν 3) (P.ν 5)
    (read-class 3 6 3 (P.ν 0)) (read-class 3 6 5 (P.ν 0))
    ∙ cong (image 6 3) (P.ν·ν 0)

  sigma-eta : ση.product σ η ≡ σ·η
  sigma-eta = ση.evaluate σ η (projection 1) (P.η 13)
    (read-class 7 2 1 (projection 0)) (read-class 1 8 13 (P.η 0))

  eta-sigma : ησ.product η σ ≡ σ·η
  eta-sigma = ησ.evaluate η σ (P.η 7) (projection 1)
    (read-class 1 8 7 (P.η 0)) (read-class 7 2 1 (projection 0))
    ∙ cong (image 8 1) EtaSigma.commute

  ν·ν² : νν².product ν ν² ≡ ν³
  ν·ν² = νν².evaluate ν ν² (P.ν 6) (Stem.suspend 6 P.ν² 5)
    (read-class 3 6 6 (P.ν 0)) (read-class 6 3 5 P.ν²)
    ∙ cong (image 9 0) (cong (ST.map (P.ν 6 ∘∙_)) (sym (P.ν·ν 6)))

  ν²·ν : ν²ν.product ν² ν ≡ ν³
  ν²·ν = ν²ν.evaluate ν² ν (Stem.suspend 6 P.ν² 3) (P.ν 11)
    (read-class 6 3 3 P.ν²) (read-class 3 6 11 (P.ν 0))
    ∙ cong (image 9 0) (cong (ST.map (_∘∙ P.ν 12)) (sym (P.ν·ν 3))
      ∙ cong ∣_∣₂ (∘∙-assoc (P.ν 6) (P.ν 9) (P.ν 12)))

  ν³-assoc : ν²ν.product (νν.product ν ν) ν ≡ νν².product ν (νν.product ν ν)
  ν³-assoc = cong (λ z → ν²ν.product z ν) ν·ν ∙ ν²·ν ∙ sym ν·ν² ∙ cong (νν².product ν) (sym ν·ν)

  sigma-eta-square : ση².product σ η² ≡ σ·η²
  sigma-eta-square = ση².evaluate σ η² (projection 2) (P.η² 13)
    (read-class 7 2 2 (projection 0)) (read-class 2 7 13 (P.η² 0))
    ∙ cong (image 9 0) (cong (ST.map (projection 2 ∘∙_)) (sym (P.η·η 14)))

private
  e = fst (from-base 8 1)
  E = suspMapπ'Hom {A = S₊∙ 10} 18

  abstract
    right : (x : fst (Stem.G 8 0)) →
      EtaRight.product (image 8 1 x) η ≡ image 9 0 (A.right-η x)
    right = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      EtaRight.evaluate (image 8 1 ∣ f ∣₂) η (suspMap 17 f) (P.η 15)
        (read-class 8 1 1 f) (read-class 1 8 15 (P.η 0))

    left : (x : fst (Stem.G 8 0)) →
      EtaLeft.product η (image 8 1 x) ≡ image 9 0 (A.left-η x)
    left = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      EtaLeft.evaluate η (image 8 1 ∣ f ∣₂) (P.η 8) (suspMap 17 f)
        (read-class 1 8 8 (P.η 0)) (read-class 8 1 1 f)

    up : (x : fst (Stem.G 8 0)) → A.right-η x ≡ fst E (ST.map (_∘∙ P.η 15) x)
    up = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (sym (suspend-composite-at 17 18 f (P.η 15)))

abstract
  commute : (x : fst (G 8 1)) → EtaLeft.product η x ≡ EtaRight.product x η
  commute x =
      cong (EtaLeft.product η) (sym (secEq e x))
    ∙ left (invEq e x) ∙ cong (image 9 0) (A.commute (invEq e x))
    ∙ sym (right (invEq e x))
    ∙ cong (λ y → EtaRight.product y η) (secEq e x)

  ν̄·η : EtaRight.product ν̄ η ≡ ν³
  ν̄·η = right N.ν̄ ∙ cong (image 9 0)
    (up N.ν̄ ∙ cong (fst E) T.ν̄η
      ∙ cong ∣_∣₂ (suspend-composite-at 12 18 (P.ν 5) (Stem.suspend 6 P.ν² 5))
      ∙ cong (ST.map (P.ν 6 ∘∙_)) (sym (P.ν·ν 6)))

  η·ν̄ : EtaLeft.product η ν̄ ≡ ν³
  η·ν̄ = commute ν̄ ∙ ν̄·η

  ση·η : EtaRight.product σ·η η ≡ σ·η²
  ση·η = right M.ση ∙ cong (image 9 0)
    (cong (ST.map (_∘∙ P.η 16)) (cong ∣_∣₂ (suspend-composite-at 16 17 (projection 1) (P.η 14)))
      ∙ cong ∣_∣₂ (∘∙-assoc (projection 2) (P.η 15) (P.η 16)))

  η·ση : EtaLeft.product η σ·η ≡ σ·η²
  η·ση = commute σ·η ∙ ση·η

private
  module Commute = P.Product 8 10 (P.η 7) (projection 2)
  abstract
    shifted : ∣ P.η 9 ∘∙ projection 4 ∣₂ ≡ fst (fst (Stem.stabilize 8 2)) M.ση
    shifted = Commute.image EtaSigma.commute 2

abstract
  η²·σ : η²σ.product η² σ ≡ σ·η²
  η²·σ = η²σ.evaluate η² σ (P.η² 7) (projection 3)
    (read-class 2 7 7 (P.η² 0)) (read-class 7 2 3 (projection 0))
    ∙ cong (image 9 0) (cong (ST.map (_∘∙ projection 4)) (sym (P.η·η 7))
      ∙ cong ∣_∣₂ (∘∙-assoc (P.η 8) (P.η 9) (projection 4))
      ∙ cong (ST.map (P.η 8 ∘∙_)) shifted)
    ∙ sym (left M.ση) ∙ η·ση

private
  abstract
    double : (x : fst (G 8 1)) → pos 2 ℤ[ G 9 0 ]· EtaRight.product x η ≡ zero-class 9 0
    double x = cong (pos 2 ℤ[ G 9 0 ]·_) (EtaRight.agrees x η)
      ∙ sym (homPresℤ· (EtaRight.by-left x) η (pos 2))
      ∙ cong (fst (EtaRight.by-left x)) twice ∙ IsGroupHom.pres1 (snd (EtaRight.by-left x))
      where
      twice : pos 2 ℤ[ G 1 8 ]· η ≡ zero-class 1 8
      twice = cong (pos 2 ℤ[ G 1 8 ]·_) (sym (first-at-one 8))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom (first 8)) (1 , tt) (pos 2))
        ∙ IsGroupHom.pres1 (snd (first 8))

abstract
  twice-ν³ : pos 2 ℤ[ G 9 0 ]· ν³ ≡ zero-class 9 0
  twice-ν³ = cong (pos 2 ℤ[ G 9 0 ]·_) (sym ν̄·η) ∙ double ν̄

  twice-ση² : pos 2 ℤ[ G 9 0 ]· σ·η² ≡ zero-class 9 0
  twice-ση² = cong (pos 2 ℤ[ G 9 0 ]·_) (sym ση·η) ∙ double σ·η
