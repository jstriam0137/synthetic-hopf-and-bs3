{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinLoopCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomRedGr; coHomFun; coHomEquiv)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as H

module At (B : Type₀) (b₀ : B) (t : ℕ) (G : AbGroup ℓ-zero) where
  module P = L.At B b₀
  module F = Faces.At B b₀

  pull : {m s : ℕ} (u : L.Label m s) → AbGroupEquiv (coHomGr t G (P.A.Loops s)) (coHomGr t G (P.Total u))
  pull u = coHomEquiv t (equivToIso (P.chart u))

  -- Vertex numbering is the one used by the actual cone characteristic maps.
  -- This equality compares the two orders of pullback for arbitrary classes.
  deletion : {m s : ℕ} (u : L.Label m (suc s)) (i : Fin (suc (suc s)))
    (v : coHomGr t G (P.A.Loops s) .fst)
    → coHomFun t (F.forget u i) (pull (Faces.selected u i .fst) .fst .fst v)
    ≡ pull u .fst .fst (coHomFun t (P.A.face (Faces.position i)) v)
  deletion u i = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ g →
    cong ST.∣_∣₂ (funExt λ z → cong g (F.face-chart u i z))

  module Layer (m s : ℕ) where
    module C = H.At B b₀ m s t G using (module Layer; T; d; coordinates)
    coordinates : AbGroupEquiv (coHomRedGr C.d G C.Layer.Layer)
      (ΠAbGroup {X = C.T} (λ _ → coHomGr t G (P.A.Loops s)))
    coordinates = compGroupEquiv C.coordinates (H.pointwise (λ u → invGroupEquiv (pull u)))
