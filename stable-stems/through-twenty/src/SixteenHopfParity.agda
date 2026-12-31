{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenHopfParity where

-- A nonzero cup square over F₂ would persist on the attachment
-- S⁷⁵ → S⁶⁰, contradicting the finite first-line calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Relation.Nullary using (¬_)

private module Obstruction where
  -- The finite d₂ obstruction only needs a nonzero Sq¹⁶ on the cone.
  -- Allow any attachment, so the same test rules out Hopf invariant one
  -- and gives a parity theorem on the entire critical homotopy group.
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.Data.Nat using (_∸_; znots)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  import Cubical.HITs.PropositionalTruncation as PT
  open import OctonionicMultiplication using (octonionic-hspace)
  import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degrees
  import HopfInvariantOne.Geometry.SphericalInitialLifts as Lifts
  import HopfInvariantOne.Geometry.SphereFiveFirstLineSurvivor as Survivor
  import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
  import HopfInvariantOne.Geometry.Degree17DetectedWindowFromTwelve as Window
  import HopfInvariantOne.Geometry.Degree17EightTargetComparison as Target
  import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
  import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
  import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
  import HopfInvariantOne.Algebra.HomologyNonzeroUnique as Unique
  import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
  import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as One
  import HopfInvariantOne.Geometry.FiniteEMTower as EM
  import HopfInvariantOne.Algebra.WangCobarTargets as Cobar
  import HopfInvariantOne.Geometry.FiniteJoinCutoffSeventeen as Cutoff

  module Test = Degrees.Parameters 14 40

  private
    module At (r : Five.At.Stage.R.RealizationData 59)
      (s : Eight.At.Next.R.RealizationData r) (o : Window.At.Terminal r s) where
      module P = Eight.At.Next.R.Chosen r s using (module S)
      module E = EM.Stage {X = P.S.next} {L = One.coordinates} (o .fst) using (next; projection)
      module T = Target.At.Terminal.Tail r s (o .fst) (o .snd) {U = E.next} (idfun∙ E.next) using (target-map)
      module G = Five.At.Stage.R.Chosen 59 r using (module S)
      module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p))
        {X₂ = G.S.next} {X₃ = P.S.next} {X₄ = E.next} {X₅ = E.next}
        G.S.projection P.S.projection E.projection (idfun∙ E.next) using (module Page)
      module D = F.Page.Differential
      module R = Top.At r using (read; faithful)
      module Z = Unique.At F.Page.source R.read R.faithful using (zero-on-survivor)

      vanish : Test.Data → (x : D.SH.Homology .fst) → D.d2Hom .fst x ≡ D.TH.Hg.0g
      vanish (f , w) x = PT.rec (D.TH.Hg.is-set _ _)
        (λ { (y , ny , dy) → Z.zero-on-survivor D.d2Hom x y ny dy })
        (A.In.survivor P.S.projection E.projection (idfun∙ E.next) w L.lift)
        where
        j : Fin 5
        j = fsuc (fsuc (fsuc (fsuc fzero)))
        module A = Survivor.At 58 j 70 (15 , refl) Test.bound f r
        module L = Lifts.Initial.Other 58 74 (λ p → znots (cong (_∸ 60) p)) f

      excludes : Base.At.N.Witness r s o → ¬ Test.Data
      excludes (x , reads , hit) h = Cobar.base-nonzero
        (sym hit ∙ cong (T.target-map .fst) (vanish h x) ∙ IsGroupHom.pres1 (T.target-map .snd))

  abstract
    excludes : ¬ Test.Data
    excludes h = PT.rec isProp⊥ (λ { (r , s , o , w) → At.excludes r s o w h })
      (Cutoff.finite-base octonionic-hspace)

open import Cubical.Data.Nat.Order using (≤-refl; isProp≤)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Pushout using (cofib∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.IteratedTopSquare as S
import HopfInvariantOne.Geometry.FirstLineWitnessDegrees as Degree
import CriticalSquareReduction as Reduction
open Reduction.At 14 using (NoSquare)

private
  module D = Degree.Parameters 14 40
  module At (f : S₊ 31 → S₊ 16) (u : coHom 16 ℤ/2 (typ (cofib∙ f)))
    (nz : ¬ (_⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 32)) where

    original : Witness (cofib∙ f) 16 16 ≤-refl
    original = S.unreduced (cofib∙ f) 15 16 ≤-refl u
      (λ p → nz (sym (SqH-top 16 ≤-refl u) ∙ p))

    module Stable = S.SphereMap 30 15 f
    module A = Stable.Square 16 16 ≤-refl original

    data-at-sixty : D.Data
    data-at-sixty = Stable.pointed 43 ,
      subst (Witness (cofib∙ (Stable.iter 44)) 60 16) (isProp≤ _ _) (A.persists 44)

open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import SixteenCriticalHopf using (NoOne; Even; even; onto)
open import SuspensionComposition using (iterate)

abstract
  mod-two : NoSquare
  mod-two f u p = Obstruction.excludes (At.data-at-sixty f u p)

  excludes : NoOne
  excludes = Reduction.At.excludes 14 mod-two

  parity : Even
  parity = even excludes

  double : isSurjective (iterate 29 14 2)
  double = onto excludes
