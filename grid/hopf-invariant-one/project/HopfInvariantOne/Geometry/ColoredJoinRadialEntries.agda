{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialEntries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinRadialTarget as Upper
import HopfInvariantOne.Geometry.ColoredJoinPathRadialIncidence as Hit
import HopfInvariantOne.Geometry.ColoredJoinTotalIncidence as Incidence
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R
import HopfInvariantOne.Geometry.ColoredJoinLoopCoefficients as Loop
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)

import HopfInvariantOne.Geometry.ColoredJoinRadialColumn as Column
import HopfInvariantOne.Geometry.ColoredJoinLayerDifferential as Global

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) where
  open Column.At B b₀ m s t v public using (module Entry)
  module U = Upper.At B b₀ m s t v using (resolve)
  module D = Global.At B b₀ m s (s + t) ℤ/2 using (differential)
  module P = Loop.At B b₀ t ℤ/2 using (pull)
  module Bar = L.At.A B b₀ using (Loops; face)
  module Incident (i : F.Fin (suc (suc s))) (f : Bar.Loops s → EM ℤ/2 t) where
    u = Faces.selected v i .fst
    module E = Entry u f using (module Q; value)
    module I = Hit.PathCell.On B b₀ m s t v i f using (deleted; actual)
    coefficient : E.value ≡ P.pull v .fst .fst (coHomFun t (Bar.face (Faces.position i)) ST.∣ f ∣₂)
    coefficient = U.resolve (D.differential .fst E.Q.class) ST.∣ I.deleted ∣₂ I.actual
