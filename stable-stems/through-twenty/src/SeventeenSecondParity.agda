{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSecondParity where

-- H₁₅ lands in the involution subgroup of the third stem. It kills
-- the E₁₅ kernel because W₁₅ is twice an octonionic class. Extend
-- the reading to S¹⁶ along the line selected by η*η.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module SplitParityDescent where
  -- For K → A → B exact at A, extend a homomorphism on K that kills
  -- the first kernel. A specified section of A → B gives a canonical
  -- extension vanishing on that section.
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.CyclicPower using (module Generated)
  import JamesDifferential
  import SplitThroughKernel
  open IsGroupHom

  module Along {K A B C : Group₀} (c : Comm A)
      (i : GroupHom K A) (p : GroupHom A B) (h : GroupHom K C)
      (zero : (x : fst K) → isInKer p (fst i x))
      (exact : (x : fst A) → isInKer p x → isInIm i x)
      (ignore : (x : fst K) → isInKer i x → isInKer h x) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      module Z = GroupStr (snd C)

      onto-kernel : GroupHom K (kerGroup p)
      fst onto-kernel x = fst i x , zero x
      snd onto-kernel = makeIsGroupHom λ x y → kerGroup≡ p (pres· (snd i) x y)

      inc : GroupHom (kerGroup p) A
      inc = fst , makeIsGroupHom (λ _ _ → refl)

      module D = JamesDifferential.Along.Onto onto-kernel h
        (λ x q → ignore x (cong fst q))
        (λ { (v , t) → T.map (λ { (x , q) → x , kerGroup≡ p q }) (exact v t) }) using (hom; triangle)

      project : GroupHom (DirProd (kerGroup p) B) (kerGroup p)
      project = fst , makeIsGroupHom (λ _ _ → refl)

    module With (s : GroupHom B A) (section : (y : fst B) → fst p (fst s y) ≡ y) where
      private
        module S = SplitThroughKernel.Split c inc p s (kerGroup≡ p) snd
          (λ x h → T.∣ (x , h) , refl ∣₁) section using (chart)
        e = fst S.chart
      extend : GroupHom A C
      extend = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv S.chart))
        (compGroupHom project D.hom)

      abstract
        triangle : (x : fst K) → fst extend (fst i x) ≡ fst h x
        triangle x = cong (fst extend)
          (sym (cong (fst i x X.·_) (pres1 (snd s)) ∙ X.·IdR _))
          ∙ cong (λ z → fst D.hom (fst z)) (retEq e (fst onto-kernel x , Y.1g))
          ∙ D.triangle x

        on-section : (y : fst B) → isInKer extend (fst s y)
        on-section y = cong (fst extend) (sym (X.·IdL _))
          ∙ cong (λ z → fst D.hom (fst z)) (retEq e (GroupStr.1g (snd (kerGroup p)) , y))
          ∙ pres1 (snd D.hom)

    module Binary (r : GroupEquiv (ℤGroup/ 2) B) (v : fst A)
      (period : pos 2 ℤ[ A ]· v ≡ X.1g) (hit : fst p v ≡ fst (fst r) fone) where
      private
        line = Generated.hom A v 1 period
        s = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv r)) line
        abstract
          triangle-bit : (j : fst (ℤGroup/ 2)) → fst p (fst line j) ≡ fst (fst r) j
          triangle-bit = ℤ/2-elim
            {A = λ j → fst p (fst line j) ≡ fst (fst r) j}
            (pres1 (snd p) ∙ sym (pres1 (snd r))) (cong (fst p) (X.·IdR v) ∙ hit)

          section : (y : fst B) → fst p (fst s y) ≡ y
          section y = triangle-bit (invEq (fst r) y) ∙ secEq (fst r) y
      open With s section public using (extend; triangle; on-section)

import Cubical.Data.Sum as Sum
open import Cubical.Data.Nat using (snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'-comm; 1π')
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableSecond using (second-stem)
open import StableStems.Third using (third-stem)
open import MuProduct using (module Right)
open import WhiteheadHalfFifteen using (half; twice)
open import StablePrecomposition using (module StableRight)
open import SeventeenRimColumns
open import SeventeenRimReadings using (module B; cube; lift-low; module N₁₆)
open import SixteenRimLift using (Live)
import ChosenEtaSixteen
import SeventeenEtaColumns as Marks
import SixteenRimColumn as Third
import CyclicInvolutionLine

import ParityAndQuotient
import NineKernel
open IsGroupHom

module Line = CyclicInvolutionLine.At {Third.F} (π'-comm 28 {A = S₊∙ 27}) 23 12 (third-stem 22) refl
module L = Line.L
private
  module K = NineKernel.James.Degree 13 30 using (attaching; preimage)
  abstract
    order : (x : fst A₁₅) → isInKer L.scale (fst H₁₅ x)
    order x = Third.two _ (Fourteen.killed x)

    killed : (v : π' 32 (S₊∙ 29)) → isInKer H₁₅ (fst K.attaching v)
    killed = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let f = StableRight.precompose 3 24 u (S₊∙ 15)
      in cong (fst H₁₅) (cong (fst f) (sym twice) ∙ homPresℤ· f half (pos 2))
         ∙ homPresℤ· H₁₅ (fst f half) (pos 2) ∙ order _

abstract
  cube-live : ¬ (cube ≡ 1π' 30)
  cube-live p = snotz (Third.U.detect 12 p)

  zero : (x : fst A₁₅) → isInKer E₁₅ x → isInKer H₁₅ x
  zero x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst H₁₅) (sym t) ∙ killed v })
    (K.preimage (11 , refl) (10 , refl) x p)

restricted : GroupHom A₁₅ L.group
fst restricted x = fst H₁₅ x , order x
snd restricted = makeIsGroupHom λ x y → kerGroup≡ L.scale (pres· (snd H₁₅) x y)

private
  module Extension = SplitParityDescent.Along (π'-comm 31 {A = S₊∙ 16})
    E₁₅ H₁₆ restricted Fifteen.suspends Fifteen.exact (λ x p → kerGroup≡ L.scale (zero x p))
    using (module Binary)
  x = fst ChosenEtaSixteen.chosen
  t = fst (Right.by-η (S₊∙ 16) 29) x

  abstract
    hit : fst H₁₆ t ≡ B.one
    hit = N₁₆.natural x ∙ cong (fst (Right.by-η (S₊∙ 29) 27))
      (snd (snd ChosenEtaSixteen.chosen)) ∙ sym Marks.square25

module D = Extension.Binary (second-stem 25) t (Right.twice (S₊∙ 16) 29 x) hit
parity = D.extend

module From (h : Live) where
  abstract
    detects : fst parity wη² ≡ Line.marked
    detects = T.rec (Line.V.is-set _ _) (λ { (v , t , p) →
      cong (fst parity) (sym t) ∙ D.triangle v ∙ kerGroup≡ L.scale p }) (lift-low h)

    sees : ¬ isInKer parity wη²
    sees p = cube-live (cong fst (sym detects ∙ p))

    nonzero : ¬ (wη² ≡ 1π' 33)
    nonzero p = sees (cong (fst parity) p ∙ pres1 (snd parity))

    unique : (x : fst A₁₆) → isInKer E₁₆ x → isInKer parity x → x ≡ 1π' 33
    unique x p q = T.rec (ST.squash₂ _ _) (Sum.rec (λ z → z) (λ z → Empty.rec
      (sees (cong (fst parity) (sym z) ∙ q)))) (sixteen x p)

  module Split = ParityAndQuotient.At E₁₆ parity Line.marked Line.cases onto
    unique T.∣ wη² , killed₁₆ , sees ∣₁
