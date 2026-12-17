{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableThird where

-- The two primary Whitehead terms vanish after two suspensions.
-- Their James values are independent. Of the eight possible
-- James values at most two can contribute to the stable image.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StableEtaBound using (read; module High)
open import PrimaryImage using (primary; killed; V)
open import PrimaryEpsilon using (b; ε₆)
open import PrimaryCosets using (Lifts)
open import NineQuotient using (at-eleven)
open import NineProducts using (sum)
open import SplitKernel using (a₁; a₂)
open import MuClassification using (Candidate; module Five)
import StemSeven.RimRunJames as Pairs
import PrimarySurvival
import PrimaryStable
import StableEtaKernel
import JamesTest
import FourJoint
open IsGroupHom

private
  module A = GroupStr (snd (Stem.G 9 0))
  module B = GroupStr (snd Five.A₅)
  rest = compGroupHom (iterate 15 4 8) High.clean
  abstract
    vanishes : (v : fst V) → isInKer read (fst primary v)
    vanishes v = cong (fst rest) (killed v) ∙ pres1 (snd rest)

  module At (c : Candidate) (u : fst V) (r : Lifts u) (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module J = StableEtaKernel.On h p
    module P = PrimaryStable.At c
    e = at-eleven c
    x = fst primary ε₆
    y = fst primary u
    s = fst J.H x
    t = fst J.H y

    abstract
      high : fst (fst e) a₂ ≡ fst (fst e) a₁ A.· fst PrimaryStable.stable (fst PrimaryEpsilon.read u)
      high = sum c ∙ cong (fst (fst e) a₁ A.·_) (sym (PrimaryStable.lifted u r))

    low = PrimaryEpsilon.On.value h p
    avoid = P.P.avoid t (fst PrimaryEpsilon.read u) high
      (cong (PrimaryStable.Axis.project (Stem.G 9 0) e) (PrimarySurvival.On.stable h p u))

    module Q = FourJoint.On read J.H x y (vanishes ε₆) (vanishes u)
      (λ a → PrimaryEpsilon.nonzero (sym low ∙ a)) (fst avoid) (λ a → snd avoid (a ∙ low))
      (cong (s B.·_) (sym (B.·IdR s)) ∙ Five.exponent s)

    abstract
      estimate : ImageBound 4 (fst read)
      estimate = Q.bound (λ l f → Five.bound l (λ i → fst J.H (f i))) J.bound

  prop = isPropImageBound 4 (fst read)

abstract
  bound : ImageBound 4 (fst read)
  bound = T.rec prop (λ c → T.rec prop (λ { (u , r) → T.rec prop
    (λ { (h , p) → At.estimate c u r h p }) Pairs.extension }) PrimaryCosets.exists)
    MuClassification.exists
