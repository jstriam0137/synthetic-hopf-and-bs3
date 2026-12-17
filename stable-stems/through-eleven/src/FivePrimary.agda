{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FivePrimary where

private
  module PrimaryVanishing where
    -- Transport absence of p-primary torsion without a finiteness hypothesis.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; _^_)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import MultipleLift using (Divides)
    open import PrimeTransfer using (module Powers)

    Free : (p : ℕ) → Group₀ → Type₀
    Free p G = (x : fst G) → pos p ℤ[ G ]· x ≡ GroupStr.1g (snd G) → x ≡ GroupStr.1g (snd G)

    module At (p : ℕ) (G : Group₀) (test : Free p G) where
      private module A = GroupStr (snd G)
      open Powers p G (λ x → test (pos p ℤ[ G ]· x)) using (reduce)

      abstract
        zero : (k : ℕ) (x : fst G) → pos (p ^ k) ℤ[ G ]· x ≡ A.1g → x ≡ A.1g
        zero k x e = test x (reduce k x e)

        trivial : (c : Comm G) (k : ℕ) → isContr (fst (Torsion.group G c (p ^ k)))
        trivial c k = GroupStr.1g (snd (Torsion.group G c (p ^ k))) , λ x →
          kerGroup≡ (Torsion.scale G c (p ^ k)) (sym (zero k (fst x) (snd x)))

        transfer : {B : Group₀} (f : GroupHom G B) → Divides p f → Free p B
        transfer {B} f lifts y e = T.rec (GroupStr.is-set (snd B) _ _) (λ { (v , q , r) →
          sym r ∙ cong (fst f) (test v q) ∙ IsGroupHom.pres1 (snd f) })
          (lifts A.1g y (e ∙ sym (IsGroupHom.pres1 (snd f))))

-- There is no 5-primary torsion in stem eleven on odd spheres
-- starting at S³, or at any stable stage or spectrum cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import MultipleLift using (Divides; module By)
open import SuspensionComposition using (iterate)
open PrimaryVanishing using (Free; module At)
import SpectrumCharts as Truncation
import FiveLow
import EleventhTransfer as Step
import WordTestFour
import WordTestSix
import WordTestEight
import WordTestTen
import WordTransfer

module Three = At 5 FiveLow.G FiveLow.zero

private
  module B = By 5
  half : Inverse 5 2
  half = inverse 5 2 3 1 refl
  third : Inverse 5 3
  third = inverse 5 3 2 1 refl

  abstract
    first : Divides 5 (iterate 13 2 2)
    first = WordTransfer.On.By.transfer 0 5 (WordTestFour.general 5 half third)
    second : Divides 5 (iterate 15 4 2)
    second = WordTransfer.On.By.transfer 2 5 (WordTestSix.general 5 half third)
    next : Divides 5 (iterate 17 6 2)
    next = WordTransfer.On.By.transfer 4 5 (WordTestEight.general 5 half)
    last : Divides 5 (iterate 19 8 2)
    last = WordTransfer.On.By.transfer 6 5 (WordTestTen.general 5 half)

module Five = At 5 (π'Gr 15 (S₊∙ 5)) (Three.transfer (iterate 13 2 2) first)
module Seven = At 5 (π'Gr 17 (S₊∙ 7)) (Five.transfer (iterate 15 4 2) second)
module Nine = At 5 (π'Gr 19 (S₊∙ 9)) (Seven.transfer (iterate 17 6 2) next)
module Eleven = At 5 (π'Gr 21 (S₊∙ 11)) (Nine.transfer (iterate 19 8 2) last)

module Range = Stem 11

abstract
  base : Free 5 (Range.G 0)
  base = Three.transfer (iterate 13 2 10) Step.at-five

private module Initial = At 5 (Range.G 0) base
module Stable (k : ℕ) = At 5 (Range.G k)
  (Initial.transfer (GroupEquiv→GroupHom (Range.stabilize k)) (By.equivalence 5 (Range.stabilize k)))
module Spectrum (k : ℕ) = At 5 (Truncation.G 11 k)
  (Initial.transfer (GroupEquiv→GroupHom (Truncation.from-base 11 k))
    (By.equivalence 5 (Truncation.from-base 11 k)))
