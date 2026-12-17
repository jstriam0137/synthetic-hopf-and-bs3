{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddOrder where

private
  module TenthOddBridge where
    -- The unmarked stable computation needs only the fourth suspension.
    -- The shifted Toda residue identifies the generator and determines
    -- the order-nine summand on the two preceding spheres.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StableStems.Range using (module Stem)
    open import StemSeven.PrimaryAssembly using (α₃)
    open import StemSeven.SixKernel using (E)
    open import StemSeven.CoprimeSplit using (product)
    open import TenthSuspensions using (A)
    open import FourthTest using (x₅; bottom; survives-eight; criterion; Survives)
    open import BetaProductTest using (Live)
    import BetaProductTest
    import BetaTriple
    import BetaFive
    import BetaSeven
    import BetaResidue
    import JamesOddLower
    import SixthCyclic
    import SixthExponent
    import SpectrumCharts as Spectrum
    import TenthOddCriterion
    import LowerCharts
    import NinthTorsion

    module FromProduct (nz : Survives) where
      module Relative = JamesOddLower.FromBottom x₅ bottom (survives-eight nz) SixthCyclic.bound
      open Relative public using (stable; kernel-chart; descends)

      abstract
        spheres : (k : ℕ) → T.∥ GroupEquiv (ℤGroup/ 6) (Stem.G 10 k) ∥₁
        spheres k = T.map (λ e → compGroupEquiv e (Stem.stabilize 10 k)) stable

        spectrum : (k : ℕ) → T.∥ GroupEquiv (ℤGroup/ 6) (Spectrum.G 10 k) ∥₁
        spectrum k = T.map (λ e → compGroupEquiv e (Spectrum.from-base 10 k)) stable

        post : ¬ isInKer BetaTriple.post (fst E α₃)
        post p = nz (transport (sym criterion) p)

      module WithResidue (r : Live) where
        abstract
          detected : ¬ (BetaSeven.β₁ ≡ 1π' 17)
          detected = BetaProductTest.detects SixthExponent.annihilate r α₃ post

          order-nine : (x : fst (A 5)) → BetaFive.Member x → ¬ (pos 3 ℤ[ A 5 ]· x ≡ 1π' 15)
          order-nine x p = transport (sym (BetaResidue.criterion x p))
            (r , BetaProductTest.product _ post)

        module Marked = TenthOddCriterion.Marked detected

        module At (x : fst (A 5)) (p : BetaFive.Member x) =
          NinthTorsion.Generator x (BetaTriple.nine x p) (order-nine x p)

        Lower = DirProd LowerCharts.Binary (ℤGroup/ 9)

        abstract
          nine : T.∥ GroupEquiv (ℤGroup/ 9) NinthTorsion.B ∥₁
          nine = T.map (λ { (x , p) → At.chart x p }) BetaFive.exists

          five : T.∥ GroupEquiv Lower (A 5) ∥₁
          five = T.map2 (λ e f → compGroupEquiv (product idGroupEquiv e) f) nine LowerCharts.five

          six : T.∥ GroupEquiv Lower (A 6) ∥₁
          six = T.map2 (λ e f → compGroupEquiv (product idGroupEquiv e) f) nine LowerCharts.six

-- The two tests for the unstable bracket collapse to one. The
-- marked product need only survive the fourth suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation as ST using ()
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.FromThree using (S)
open import StemSeven.PrimaryAssembly using (α₃; α₃-period; α₃-nonzero)
open import StemSeven.SixKernel using (E)
open import StemSeven.TorsionTransfer using (inverse)
open import UnstableClient using (six-injective)
open import TenthSuspensions using (A)
open import FourthTest using (x₅; Survives)
open import BetaResidue using (read; computes; same-test)
open import BetaLive using (live)
import FourthTest
import BetaFive
import BetaTriple

private
  abstract
    right : ¬ isInKer read (fst E α₃)
    right z = α₃-nonzero (sym (snd (inverse 3 80 2 53 refl) S α₃ α₃-period)
      ∙ cong (pos 2 ℤ[ S ]·_) (six-injective _ (homPresℤ· E α₃ (pos 80) ∙ z))
      ∙ rUnitℤ· S (pos 2))

    compare : (c : BetaTriple.Candidate) →
      isInKer BetaTriple.post (fst c) ≡ (x₅ ≡ 1π' 15)
    compare c = same-test (fst c) (λ z → live (computes c ∙ z))
      ∙ sym (same-test (fst E α₃) right) ∙ sym FourthTest.criterion

abstract
  criterion : (x : fst (A 5)) → BetaFive.Member x →
    (pos 3 ℤ[ A 5 ]· x ≡ 1π' 15) ≡ (x₅ ≡ 1π' 15)
  criterion x p = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
    (λ h → T.rec (ST.squash₂ _ _) (λ c → transport (equation c) h) BetaTriple.exists)
    (λ h → T.rec (ST.squash₂ _ _) (λ c → transport (sym (equation c)) h) BetaTriple.exists)
    where
    equation : (c : BetaTriple.Candidate) →
      (pos 3 ℤ[ A 5 ]· x ≡ 1π' 15) ≡ (x₅ ≡ 1π' 15)
    equation c = BetaTriple.criterion x p c ∙ compare c

module FromProduct (nz : Survives) where
  open TenthOddBridge.FromProduct nz public using (kernel-chart; descends)
  open TenthOddBridge.FromProduct.WithResidue nz live public
