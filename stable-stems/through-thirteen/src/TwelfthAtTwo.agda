{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthAtTwo where

-- The two-primary James image in π₁₅(S⁵) is exactly the suspended
-- Hopf image of π₁₂(S³). Both axes are realized through S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isMono; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import TenthSuspensions using (A)
open import ThreeByThree using (Period)
import TwelfthLower
open TwelfthLower.AtSix using (double)
open import TwelfthBinary using (D; BinaryZero; fourfold; criterion)
import StemSeven.RimRunJames as Pairs
import JamesTest
import JamesOddLower
import TenthChoices
import TenthComplete
import MuClassification as Mu
import TwelfthBinary as B
import TwelfthBoundary as O
import TwelfthBoundaryCount as Count
import TwelfthJamesImage as I

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = I.At h p
  module F = M.F
  module J = M.J
  private
    c₅ = π'-comm 13 {A = S₊∙ 5}
    module With (c : Mu.Candidate) where
      e : GroupEquiv Count.Binary (Torsion.group (A 5) c₅ 8)
      e = TenthChoices.FromSeven.at-two (TenthComplete.Lower.With.seven c)
      g = Mu.Charts.twelve-three (fst (Mu.with-representative c))
      f = compGroupHom (GroupEquiv→GroupHom g) I.image
      abstract
        mono : isMono f
        mono {u} {v} q = sym (retEq (fst g) u) ∙ cong (invEq (fst g))
          (I.mono {fst (fst g) u} {fst (fst g) v} q) ∙ retEq (fst g) v

        cover : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → isInIm I.image (fst J.H x)
        cover k x t = T.rec T.squash₁ (λ { (w , (four , live) , im) →
          T.rec T.squash₁ (λ { (v , hit) → T.map (λ { (z , q) → fst (fst g) z , q })
            (Count.Count.complete c₅ F.d JamesOddLower.period e f mono
              (λ z → I.two (fst (fst g) z)) (λ z → M.annihilate (fst (fst g) z))
              w four live v hit _ (M.period k x t) (M.exact x)) }) im }) (O.On.boundary h p)

  abstract
    image : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → isInIm I.image (fst J.H x)
    image k x t = T.rec T.squash₁ (λ c → With.cover c k x t) Mu.exists

    through-six : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → M.M.Realized x
    through-six k x t = M.realize x (image k x t)

abstract
  binary : BinaryZero double
  binary = T.rec (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _)
    (λ { (h , p) → B.Compare.sufficient h p (At.through-six h p) }) Pairs.extension

  on-three : BinaryZero fourfold
  on-three = transport criterion binary
