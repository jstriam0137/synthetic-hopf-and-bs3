{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableProducts where

-- Public statements. The left factor is the outer map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; idfun∙)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Relation.Nullary using (¬_)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using (projection)
open import SpectrumCharts public
open import SpectrumPairings using (read-class)
import SpectrumPairings as Pairings
import LowProducts as P
import MarkedProducts as M

-- Degree zero acts on either side by the same signed integer.
module Scalars (s k : ℕ) where
  private
    r = k + s
    S = S₊∙ (Stem.dimension s 0)
    T = S₊∙ (suc (Stem.index s 0))
    e = fst (zeroth r)

  act : fst (G 0 r) → fst (G s k) → fst (G s k)
  act a x = invEq e a ℤ[ G s k ]· x

  abstract
    unit : (x : fst (G s k)) → act (class 0 r (idfun∙ (S₊∙ 2))) x ≡ x
    unit x = cong (λ z → z ℤ[ G s k ]· x)
      (cong (invEq e) (sym (zeroth-at-one r)) ∙ retEq e (pos 1))
      ∙ GroupStr.·IdR (snd (G s k)) x

    scale : (z : ℤ) (f : Stem.Representative s 0) →
      act (fst e z) (class s k f) ≡ Products.image s k (z ℤ[ Stem.G s 0 ]· ∣ f ∣₂)
    scale z f = cong (λ a → a ℤ[ G s k ]· class s k f) (retEq e z)
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (from-base s k)) ∣ f ∣₂ z)

    on-left : (d : S →∙ S) (f : Stem.Representative s 0) →
      act (fst e (P.Degree.degree (suc s) d)) (class s k f) ≡ class s k (d ∘∙ f)
    on-left d f = scale (P.Degree.degree (suc s) d) f
      ∙ cong (Products.image s k) (sym (P.StableRight.degree-on-left s 0 d f))

    on-right : (f : Stem.Representative s 0) (d : T →∙ T) →
      act (fst e (P.Degree.degree (Stem.index s 0) d)) (class s k f) ≡ class s k (f ∘∙ d)
    on-right f d = scale (P.Degree.degree (Stem.index s 0) d) f
      ∙ cong (Products.image s k) (sym (P.Degree.on-right (Stem.index s 0) f d))

module ThroughSeven where
  open Pairings.ThroughSeven public
  open Products using (zero-class)

  η : fst (G 1 6)
  η = class 1 6 (P.η 0)
  η² : fst (G 2 5)
  η² = class 2 5 (P.η² 0)
  ν : fst (G 3 4)
  ν = class 3 4 (P.ν 0)
  ν² : fst (G 6 1)
  ν² = class 6 1 P.ν²

  abstract
    η·η : ηη.product η η ≡ η²
    η·η = ηη.evaluate η η (P.η 1) (P.η 1)
      (read-class 1 6 1 (P.η 0)) (read-class 1 6 1 (P.η 0)) ∙ Products.η·η 5

    η·η² : ηη².product η η² ≡ pos 12 ℤ[ G 3 4 ]· ν
    η·η² = ηη².evaluate η η² (P.η 2) (P.η² 1)
      (read-class 1 6 2 (P.η 0)) (read-class 2 5 1 (P.η² 0)) ∙ Products.η·η² 4

    η²·η : η²η.product η² η ≡ pos 12 ℤ[ G 3 4 ]· ν
    η²·η = η²η.evaluate η² η (P.η² 1) (P.η 3)
      (read-class 2 5 1 (P.η² 0)) (read-class 1 6 3 (P.η 0)) ∙ Products.η²·η 4

    η³≡12ν : ηη².product η (ηη.product η η) ≡ pos 12 ℤ[ G 3 4 ]· ν
    η³≡12ν = cong (ηη².product η) η·η ∙ η·η²

    η³-assoc : η²η.product (ηη.product η η) η ≡ ηη².product η (ηη.product η η)
    η³-assoc = cong (λ z → η²η.product z η) η·η ∙ η²·η ∙ sym η³≡12ν

    η·ν : ην.product η ν ≡ zero-class 4 3
    η·ν = ην.evaluate η ν (P.η 3) (P.ν 1)
      (read-class 1 6 3 (P.η 0)) (read-class 3 4 1 (P.ν 0)) ∙ Products.η·ν 3

    ν·η : νη.product ν η ≡ zero-class 4 3
    ν·η = νη.evaluate ν η (P.ν 1) (P.η 5)
      (read-class 3 4 1 (P.ν 0)) (read-class 1 6 5 (P.η 0)) ∙ Products.ν·η 3

    η²·η² : η²η².product η² η² ≡ zero-class 4 3
    η²·η² = η²η².evaluate η² η² (P.η² 2) (P.η² 3)
      (read-class 2 5 2 (P.η² 0)) (read-class 2 5 3 (P.η² 0)) ∙ Products.η²·η² 3

    η²·ν : η²ν.product η² ν ≡ zero-class 5 2
    η²·ν = η²ν.evaluate η² ν (P.η² 3) (P.ν 3)
      (read-class 2 5 3 (P.η² 0)) (read-class 3 4 3 (P.ν 0)) ∙ Products.η²·ν 2

    ν·η² : νη².product ν η² ≡ zero-class 5 2
    ν·η² = νη².evaluate ν η² (P.ν 2) (P.η² 5)
      (read-class 3 4 2 (P.ν 0)) (read-class 2 5 5 (P.η² 0)) ∙ Products.ν·η² 2

    ν·ν : νν.product ν ν ≡ ν²
    ν·ν = νν.evaluate ν ν (P.ν 3) (P.ν 5)
      (read-class 3 4 3 (P.ν 0)) (read-class 3 4 5 (P.ν 0)) ∙ Products.ν·ν 1

    η·ν² : ην².product η ν² ≡ zero-class 7 0
    η·ν² = ην².evaluate η ν² (P.η 6) (Stem.suspend 6 P.ν² 1)
      (read-class 1 6 6 (P.η 0)) (read-class 6 1 1 P.ν²) ∙ Products.η·ν² 0

    ν²·η : ν²η.product ν² η ≡ zero-class 7 0
    ν²·η = ν²η.evaluate ν² η (Stem.suspend 6 P.ν² 1) (P.η 11)
      (read-class 6 1 1 P.ν²) (read-class 1 6 11 (P.η 0)) ∙ Products.ν²·η 0

-- These classes first occur above the seventh section. The maps of
-- ℤ/2 into their respective groups are injective, with no assertion
-- that they exhaust either group.
module Eight where
  open Pairings.SigmaEta public
  open M.SigmaEta.Spectrum 0 public using (inclusion; injective)
  σ : fst (G 7 1)
  σ = class 7 1 (projection 0)
  η : fst (G 1 7)
  η = class 1 7 (P.η 0)

  abstract
    marked : product σ η ≡ M.SigmaEta.Spectrum.class 0
    marked = evaluate σ η (projection 1) (P.η 13)
      (read-class 7 1 1 (projection 0)) (read-class 1 7 13 (P.η 0))

    image-of-one : fst inclusion (1 , tt) ≡ product σ η
    image-of-one = M.SigmaEta.Spectrum.image-of-one 0 ∙ sym marked

    nonzero : ¬ (product σ η ≡ Products.zero-class 8 0)
    nonzero p = M.SigmaEta.Spectrum.nonzero 0 (sym marked ∙ p)

    twice : pos 2 ℤ[ G 8 0 ]· product σ η ≡ Products.zero-class 8 0
    twice = cong (pos 2 ℤ[ G 8 0 ]·_) marked ∙ M.SigmaEta.Spectrum.twice 0

module Fourteen where
  open Pairings.SigmaSquare public
  open M.SigmaSquare.Spectrum 0 public using (inclusion; injective)
  σ : fst (G 7 7)
  σ = class 7 7 (projection 0)

  abstract
    marked : product σ σ ≡ M.SigmaSquare.Spectrum.class 0
    marked = evaluate σ σ (projection 7) (projection 13)
      (read-class 7 7 7 (projection 0)) (read-class 7 7 13 (projection 0))

    image-of-one : fst inclusion (1 , tt) ≡ product σ σ
    image-of-one = M.SigmaSquare.Spectrum.image-of-one 0 ∙ sym marked

    nonzero : ¬ (product σ σ ≡ Products.zero-class 14 0)
    nonzero p = M.SigmaSquare.Spectrum.nonzero 0 (sym marked ∙ p)

    twice : pos 2 ℤ[ G 14 0 ]· product σ σ ≡ Products.zero-class 14 0
    twice = cong (pos 2 ℤ[ G 14 0 ]·_) marked ∙ M.SigmaSquare.Spectrum.twice 0

-- Specialize the general three-cell lemma to the existing marked ν².
module SixthCheck where
  import HopfProducts
  import CayleyDicksonPointedProjection as Hopf
  import StemThree.SphereThomSqFour as Thom
  private
    module U = Hopf.Q.Hopf.Uniform
    module Test = HopfProducts.Quaternionic Hopf.projection-pointed
      (Thom.Family.witness U.family U.northChart U.totalEquiv)

  abstract
    nonzero : ¬ (∣ P.ν² ∣₂ ≡ GroupStr.1g (snd (Stem.G 6 0)))
    nonzero p = Test.ν²-nonzero (P.ν·ν 0 ∙ p)
