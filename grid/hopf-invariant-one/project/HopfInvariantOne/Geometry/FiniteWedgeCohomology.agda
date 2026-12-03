{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteWedgeCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isFinSet⊥; isFinSetUnit)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Axiom.Choice using (satAC; FinSatAC)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.HITs.Wedge.Base using (⋁gen∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergSteenrod using (module coHomTheoryGen)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (satisfies-ES-gen)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙)
open import HopfInvariantOne.Geometry.IndexedWedgeMapping using (module Family)
import HopfInvariantOne.Geometry.ColoredJoinCells as C
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as F
open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)

private
  choice : (T : Type₀) → isFinSet T → satAC ℓ-zero 2 T
  choice T (n , finite) = PT.rec (isPropΠ λ P → isPropIsEquiv _) (λ chart →
    subst (satAC ℓ-zero 2) (sym (ua (compEquiv chart (SumFin≃Fin n)))) (FinSatAC 2 n)) finite

module At (T : Type₀) (finite : isFinSet T) (A : T → Pointed₀) (G : AbGroup ℓ-zero) (n : ℕ) where
  module W = Family T A
  module E = coHomTheoryGen (satisfies-ES-gen {ℓ' = ℓ-zero} G)

  coordinates : AbGroupEquiv (coHomRedGr n G W.W) (ΠAbGroup λ t → coHomRedGr n G (A t))
  coordinates = E.Wedge→AbGroupEquiv (pos n) (choice T finite)

  on-cell : (x : coHomRedGr n G W.W .fst) (t : T)
    → coordinates .fst .fst x t ≡ coHomFun∙ n (W.enter t) x
  on-cell x t = refl

face-finite : (ps : C.Colors) (s : ℕ) → isFinSet (C.Face ps s)
face-finite [] s = isFinSet⊥
face-finite (P ∷ ps) zero = isFinSet⊎ (_ , face-finite ps 0) (Unit , isFinSetUnit)
face-finite (P ∷ ps) (suc s) = isFinSet⊎ (_ , face-finite ps (suc s)) (_ , face-finite ps s)

finite-labels : (m s : ℕ) → isFinSet (L.Label m s)
finite-labels m s = EquivPresIsFinSet (isoToEquiv (invIso (F.labels m s Unit))) (face-finite (L.colors m Unit) s)
