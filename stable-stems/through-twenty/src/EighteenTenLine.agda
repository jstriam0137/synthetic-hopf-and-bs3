{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenTenLine where

-- Both product directions of the ninth stem end in η.
-- Postcomposition by W₁₀ kills them by the preceding diagonal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; raise)
open import MuClassification using (exists)
open import MuProduct using (Nine; ν³; σ·η²; cube-axis; sigma-axis; module BracketImage)
open import NineClassification using (first; second; μ; ninth-stem; classified)
open import NineProducts using (by-η)
open import LowProducts using (η)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (along)
open import EighteenTenFibre using (A; B; P; module J)
import RightSuspension
import StemSeven.EtaPre as Pre
import EighthClassification as Eight
import SeventeenTen
import SeventeenNinePeriod as Old
open IsGroupHom

up = iterate 19 10 8
action = compGroupHom up P
private
  module R = RightSuspension.Along 17 18 10 (η 15)
  module D = Pre.With (raise 18 17 8 (η 15))
  step = iterate 17 9 1
  abstract
    vanish : (x : fst (Stem.G 8 0)) → isInKer action (fst by-η x)
    vanish x = cong (fst P) (R.natural 8 (fst step x))
      ∙ D.commute J.W.w (fst (iterate 17 9 9) x)
      ∙ cong (fst (D.At.by (S₊∙ 10))) (SeventeenTen.zero _)
      ∙ pres1 (snd (D.At.by (S₊∙ 10)))

abstract
  cube : isInKer action ν³
  cube = T.rec (ST.squash₂ _ _) (λ c → cong (fst action) (sym (cube-axis c) ∙ first c)
    ∙ vanish Eight.ν̄) exists

  composite : isInKer action σ·η²
  composite = T.rec (ST.squash₂ _ _) (λ c → cong (fst action) (sym (sigma-axis c) ∙ second c)
    ∙ vanish Eight.ση) exists

module Line = BracketImage.Constant action cube composite
z = Line.value
code : Fin 2 → fst A
code = ℤ/2-elim {A = λ _ → fst A} (1π' 28) z

abstract
  two : Killed 2 B
  two = along 2 (Cubical.Algebra.Group.MorphismProperties.compGroupEquiv (Stem.step 9 6) (Stem.step 9 7)) Old.two

  cover : (x : fst B) → T.∥ Σ[ i ∈ Fin 2 ] code i ≡ fst P x ∥₁
  cover x = T.map (λ c →
    let e = fst (ninth-stem c 8)
        b = invEq e x
    in snd (snd b) , sym (cong (fst P) (sym (secEq e x)) ∙ Line.Plane.action c b))
    exists

  small : ImageBound 2 (fst P)
  small = image-via (fst P) code cover (source-bound code (fin-bound 2))
