{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isSetΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomHom; coHomHom∙; coHomRedGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Finite
import HopfInvariantOne.Geometry.ColoredJoinRadialEntries as Entries
import HopfInvariantOne.Geometry.ColoredJoinRadialLoopLayer as Loop
import HopfInvariantOne.Geometry.ColoredJoinTotalLayerCells as Upper

import HopfInvariantOne.Geometry.ColoredJoinRadialMatrixSetup as Matrix
module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) where
  open Matrix.At B b₀ m s t v public using (module S; module U; d₁; n; face; arrow; module M)
  module E = Entries.At B b₀ m s t v using (module Incident; module Entry)
  private
    hit : (i : F.Fin n) (x : S.A .fst) → arrow .fst (S.gen (Faces.selected v i .fst) x) ≡ face i .fst x
    hit i = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      U.read v _ ∙ cong (invEq (U.J.pull v .fst)) (E.Incident.coefficient i f) ∙ retEq (U.J.pull v .fst) _
    miss : (u : L.Label m s) (x : S.A .fst) → ((i : F.Fin n) → u ≡ Faces.selected v i .fst → ⊥) →
      arrow .fst (S.gen u x) ≡ AbGroupStr.0g (U.A .snd)
    miss u = ST.elim (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ f absent →
      U.read v _ ∙ cong (invEq (U.J.pull v .fst)) (E.Entry.absent u f absent)
        ∙ IsGroupHom.pres1 (invGroupEquiv (U.J.pull v) .snd)
  -- Every term is the actual pullback along the geometric bar face.
  differential : (y : S.Y .fst) → U.coordinates .fst .fst (d₁ .fst y) v ≡
    Finite.Sum.total U.A n (λ i → face i .fst (S.coordinates .fst .fst y (Faces.selected v i .fst)))
  differential = M.Given.formula hit miss
