{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialMatrixSetup where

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
import HopfInvariantOne.Geometry.ColoredJoinRadialLoopLayer as Loop
import HopfInvariantOne.Geometry.ColoredJoinLayerDifferential as Global

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) where
  module S = Loop.At B b₀ m s t using (Y; A; gen; coordinates; diagonal; off-diagonal)
  module U = Loop.At B b₀ m (suc s) t using (Y; A; coordinates; read; module J; module R)
  module D = Global.At B b₀ m s (s + t) ℤ/2 using (differential)
  n = suc (suc s)
  d₁ : AbGroupHom S.Y U.Y
  d₁ = D.differential
  eval : AbGroupHom U.Y U.A
  eval .fst y = U.coordinates .fst .fst y v
  eval .snd = makeIsGroupHom λ x y → funExt⁻ (IsGroupHom.pres· (U.coordinates .snd) x y) v
  arrow = compGroupHom d₁ eval
  face : F.Fin n → AbGroupHom S.A U.A
  face i = coHomHom t (U.J.P.A.face (Faces.position i))
  module M = Finite.At m s v S.Y S.A U.A S.coordinates S.gen S.diagonal S.off-diagonal arrow face
    using (module Given)
