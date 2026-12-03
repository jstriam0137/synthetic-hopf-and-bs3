{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.ProjectiveCartanExpressions as E
import HopfInvariantOne.Geometry.Degree32ProjectiveWordPullback as W
import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable as Table
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as G
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open Index

data Axis : Type₀ where x y z : Axis
Product = (RP.X × RP.X) × RP.X
label : Axis → Product → RP.X
label x = snd
label y p = p .fst .snd
label z p = p .fst .fst
module P = E.At Product Axis label using (realize)
degree : Table.Exponents → ℕ
degree (a , b , c) = (c + b) + a
monomial : (e : Table.Exponents) → E.Expr Axis (degree e)
monomial (a , b , c) = E.cup (E.cup (E.power z c true) (E.power y b true)) (E.power x a true)
input-degree : ∀ row → degree (Table.probe row .fst) ≡ 16
input-degree w9-4-2-1 = refl
input-degree w10-4-2 = refl
input-degree w10-5-1 = refl
input-degree w11-4-1 = refl
input-degree w11-5 = refl
input-degree w12-3-1 = refl
input-degree w12-4 = refl
input-degree w13-2-1 = refl
input-degree w13-3 = refl
input-degree w14-2 = refl
input-degree w15-1 = refl
input-degree w16 = refl

input : Index → E.Expr Axis 16
input row = E.cast (input-degree row) (monomial (Table.probe row .fst))

module Row (r : Index) where
  private module K = W.At Product Axis label (input r) using (pullback; actual)
  pullback = K.pullback
  actual : ∀ w → pullback .fst (G.Low.value w) ≡ P.realize (W.polynomial w (input r))
  actual = K.actual

  -- Compose with the desired additive Künneth coefficient projection.
  module Read (coordinate : AbGroupHom (coHomGr 32 ℤ/2 Product) Scalars) where
    observation : AbGroupHom G.G Scalars
    observation = compGroupHom pullback coordinate
    expansion : ∀ w → observation .fst (G.Low.value w) ≡ coordinate .fst (P.realize (W.polynomial w (input r)))
    expansion w = cong (coordinate .fst) (actual w)
