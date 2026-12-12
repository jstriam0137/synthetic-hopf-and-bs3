{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJames where

-- Specialize the tower comparison to the circle bundle on ΩS³,
-- collapsing the lifted two-letter cell over its first stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreTower using (Tower)
open import StemSeven.MooreGeometry using (Geometry; Represents; reduce)
open import StemSeven.MooreReadout using (TowerTest)
open import StemSeven.MooreJamesCell public using (b; R; R₁; R₂; attaching; four; include; quotient)

Test : Type₁
Test = T.∥ Σ[ t ∈ Tower ] Σ[ g ∈ (typ (Tower.C t) → quotient) ] isConnectedFun 10 g ∥₁

private
  a = botᵣIso {A = S₊∙ 2} 9
  abstract
    represents : Represents (idfun L)
    represents = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      T.∣ fst (Iso.inv a g) , Read.pointed 8 (Iso.inv a g) ∙ cong ST.∣_∣₂ (Iso.sec a g) ∣₁

  pack : (t : Tower) (g : typ (Tower.C t) → quotient) → isConnectedFun 10 g → Geometry
  Geometry.X (pack t g c) = L
  Geometry.read (pack t g c) = idfun L
  Geometry.covers (pack t g c) = represents
  Geometry.b (pack t g c) = b
  Geometry.f (pack t g c) = attaching
  Geometry.a (pack t g c) = include
  Geometry.tower (pack t g c) = t
  Geometry.link (pack t g c) = g
  Geometry.connected (pack t g c) = c

abstract
  solve : Test → TowerTest
  solve x = reduce (T.map (λ { (t , g , c) → pack t g c }) x)
