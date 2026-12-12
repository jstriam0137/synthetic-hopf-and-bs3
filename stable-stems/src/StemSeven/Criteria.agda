{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Criteria where

-- The abstract result allows separate odd-primary classes in the fibre.
-- The specified-generator result uses the actual Whitehead boundary at
-- all three primes. All arithmetic and exhaustion are internal proofs.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.Projection using (Projection; SphereFibre; G; D₇)
open import StemSeven.Reduction using (module GG; NoHalf)
import StemSeven.Reduction as R
import StemSeven.Cyclic240 as C
import StemSeven.Cyclic120 as F
import StemSeven.Combine as Combine

Stem = GroupEquiv (ℤGroup/ 240) (π'Gr 15 (S₊∙ 9))
FibreCalculation = GroupEquiv (ℤGroup/ 120) D₇

module On (f : Projection) (sphere : SphereFibre f) where
  open R.On f sphere public renaming (at-one to column-at-one)

  -- Milestone II, directly in stable terms.
  module Specified (bd : Bound 120 (fst D₇))
    (px : pos 240 ℤ[ G ]· x ≡ GG.1g)
    (two : ¬ pos 120 ℤ[ G ]· x ≡ GG.1g)
    (three : ¬ pos 80 ℤ[ G ]· x ≡ GG.1g)
    (five : ¬ pos 48 ℤ[ G ]· x ≡ GG.1g) where
    private module Gen = C.Generated G x px two three five
    equivalence : Stem
    equivalence = Gen.equivalence (bound {120} bd)
    at-one : fst (fst equivalence) (1 , tt) ≡ ∣ suspMap 14 f ∣₂
    at-one = Gen.at-one (bound {120} bd)

  -- The checks can all be made in π₁₄ of the actual fibre.
  module Boundary (bd : Bound 120 (fst D))
    (pb : pos 120 ℤ[ D ]· b ≡ DD.1g)
    (two : ¬ pos 60 ℤ[ D ]· b ≡ DD.1g)
    (three : ¬ pos 40 ℤ[ D ]· b ≡ DD.1g)
    (five : ¬ pos 24 ℤ[ D ]· b ≡ DD.1g) where
    private
      module Gen = C.Generated G x (boundary→stable 120 pb)
        (λ e → two (stable→boundary 60 e)) (λ e → three (stable→boundary 40 e))
        (λ e → five (stable→boundary 24 e))
    equivalence : Stem
    equivalence = Gen.equivalence (bound-from-fibre {120} bd)
    at-one : fst (fst equivalence) (1 , tt) ≡ ∣ suspMap 14 f ∣₂
    at-one = Gen.at-one (bound-from-fibre {120} bd)

  module Independent (bd : Bound 120 (fst D))
    (y z : fst D)
    (pb : pos 120 ℤ[ D ]· b ≡ DD.1g)
    (py : pos 120 ℤ[ D ]· y ≡ DD.1g)
    (pz : pos 120 ℤ[ D ]· z ≡ DD.1g)
    (two : ¬ pos 60 ℤ[ D ]· b ≡ DD.1g)
    (three : ¬ pos 40 ℤ[ D ]· y ≡ DD.1g)
    (five : ¬ pos 24 ℤ[ D ]· z ≡ DD.1g) where
    module Result = Combine.On G (π'-comm 14 {A = S₊∙ 9}) x (fst lift y) (fst lift z)
      (boundary→stable 120 pb) (lift-preserves (pos 120) y py) (lift-preserves (pos 120) z pz)
      (λ e → two (stable→boundary 60 e)) (λ e → three (lift-reflects (pos 40) y e))
      (λ e → five (lift-reflects (pos 24) z e)) (bound-from-fibre {120} bd)
    open Result public using (generator; equivalence; at-one)

  -- Given a cyclic calculation of the fibre, the only issue for abstract
  -- cyclicity is whether the universal Whitehead square is divisible by two.
  module Cyclic (e : GroupEquiv (ℤGroup/ 120) D) (nh : NoHalf) where
    module U = F.From D e
    a = fst (fst e) (1 , tt)
    abstract
      two : ¬ pos 60 ℤ[ D ]· b ≡ DD.1g
      two p = nh (half-up (U.half b p))

      period : pos 240 ℤ[ G ]· x ≡ GG.1g
      period = boundary→stable 120 (U.period b)

      two-primary : ¬ pos 120 ℤ[ G ]· x ≡ GG.1g
      two-primary p = two (stable→boundary 60 p)

    module Group = Independent U.bound a a (U.period b) (U.period a) (U.period a)
      two U.third U.fifth
    open Group public using (equivalence; generator; at-one)

    module ProjectionGenerator
      (three : ¬ pos 40 ℤ[ D ]· b ≡ DD.1g)
      (five : ¬ pos 24 ℤ[ D ]· b ≡ DD.1g) where
      open Boundary U.bound (U.period b) two three five public using ()
        renaming (equivalence to specified; at-one to specified-at-one)

  -- A mere chart only enters into a proposition in this variant.
  abstract
    merely-cyclic : T.∥ FibreCalculation ∥₁ → NoHalf → T.∥ Stem ∥₁
    merely-cyclic e nh = T.rec2 T.squash₁
      (λ i j → T.∣ Cyclic.equivalence (compGroupEquiv i (invGroupEquiv j)) nh ∣₁)
      e (charts sphere)
