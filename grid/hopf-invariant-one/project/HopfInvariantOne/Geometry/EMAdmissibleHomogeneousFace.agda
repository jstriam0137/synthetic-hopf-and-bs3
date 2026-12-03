{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleHomogeneousFace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomHom)
import HopfInvariantOne.Algebra.BinaryBasisHomEquality as Lift
import HopfInvariantOne.Geometry.EMAdmissibleTensorFace as Tensor

module At (k D : ℕ) where
  module P = Tensor.At k D using (module P; module T; module From; module W)
  module J = P.P
  module T = P.T
  module From (prior : J.Previous) (m s t : ℕ) (le : t ≤ D) where
    module G = P.From.Step prior s t le using (module L; module U; axis)
    private
      module W = P.W t using (Coeff; Index; extend; extension; Full)
      X = coHomGr t ℤ/2 (J.B.P.Loops s)
      Y = W.Coeff (suc s)
      module Lifted = Lift.At (W.Index s) X Y using (agree)
      restrict : AbGroupHom (W.Full (suc s)) Y
      restrict .fst f w = f (w .fst)
      restrict .snd = makeIsGroupHom (λ _ _ → refl)
      left right : F.Fin (suc (suc s)) → AbGroupHom X Y
      left i = compGroupHom (coHomHom t (J.B.P.face i)) (GroupEquiv→GroupHom G.U.chart)
      right i = compGroupHom (GroupEquiv→GroupHom G.L.chart)
        (compGroupHom (W.extension s) (compGroupHom (T.Fh.face i) restrict))
    homogeneous : (i : F.Fin (suc (suc s))) (x : X .fst) (w : W.Index (suc s)) →
      G.U.chart .fst .fst (coHomFun t (J.B.P.face i) x) w ≡ T.I.face i (W.extend (G.L.chart .fst .fst x)) (w .fst)
    homogeneous i x = funExt⁻ (Lifted.agree G.L.comparison G.L.representative G.L.generator
      (left i) (right i) (λ v → funExt (G.axis i v)) x)
