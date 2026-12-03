{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FifteenExclusionFromTwelve where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
import HopfInvariantOne.Geometry.Degree17DetectedWindowFromTwelve as Window
import HopfInvariantOne.Geometry.Degree17TerminalFromTwelveLowWords as Low
import HopfInvariantOne.Geometry.Degree17EightTargetComparison as Target
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17FifteenAtSixty as Fifteen
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Algebra.HomologyNonzeroUnique as Unique
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as One
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Algebra.WangCobarTargets as Cobar

module At (r : Five.At.Stage.R.RealizationData 59)
  (s : Eight.At.Next.R.RealizationData r) (o : Window.At.Terminal r s) where
  private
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
    vanish : HSpace (S₊∙ 15) → (x : D.SH.Homology .fst) → D.d2Hom .fst x ≡ D.TH.Hg.0g
    vanish h x = PT.rec (D.TH.Hg.is-set _ _)
      (λ { (y , ny , dy) → Z.zero-on-survivor D.d2Hom x y ny dy })
      (Fifteen.At.In.survivor h r P.S.projection E.projection (idfun∙ E.next))
  abstract
    excludes : Base.At.N.Witness r s o → ¬ (HSpace (S₊∙ 15))
    excludes (x , reads , hit) h = Cobar.base-nonzero
      (sym hit ∙ cong (T.target-map .fst) (vanish h x) ∙ IsGroupHom.pres1 (T.target-map .snd))

abstract
  excludes-fifteen : HSpace (S₊∙ 7) → Low.Low.Covers → ¬ (HSpace (S₊∙ 15))
  excludes-fifteen hs span h = PT.rec isProp⊥
    (λ { (r , s , o , w) → At.excludes r s o w h }) (Base.finite-base hs span)
