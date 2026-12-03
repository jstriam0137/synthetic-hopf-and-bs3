{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17MooreReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Sq
import HopfInvariantOne.Geometry.SphericalInitialLifts as S
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.Degree17MooreColumn as M
import HopfInvariantOne.Geometry.MooreFundamentalSquare as Fund

private
  f = S.Initial.twice 72
  j : Fin 8
  j = fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

module At {A B : Pointed₀} (p : A →∙ B) (z : S₊∙ 74 →∙ A) (u : S₊∙ 74 →∙ B)
  (square : (x : typ (S₊∙ 74)) → u .fst (f .fst x) ≡ p .fst (z .fst x)) where
  private
    module C = Cof.PointedArrow f using (Cofiber; quotient)
    module Q = Cof.PointedArrow p using (Cofiber; quotient)
    module H = Sq.At f p z u square using (map; module In)
    module L = LES.Sequence f ℤ/2 74 using (connecting)
    module P = LES.Sequence p ℤ/2 74 using (connecting)
    module D = M.At f
    on-bottom : (v : coHomRed 74 ℤ/2 Q.Cofiber) → coHomFun∙ 74 C.quotient (coHomFun∙ 74 H.map v)
      ≡ coHomFun∙ 74 u (coHomFun∙ 74 Q.quotient v)
    on-bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ a → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 74) refl)

  detects : (g : T.E.Generators (R.CohomologySquares Q.Cofiber))
    (v : coHomRed 74 ℤ/2 A)
    → P.connecting .fst v ≡ T.E.evaluate (R.CohomologySquares Q.Cofiber) g T.third
    → ¬ (coHomFun∙ 74 u (coHomFun∙ 74 Q.quotient (g j)) ≡ 0ₕ∙ 74)
    → ¬ (coHomFun∙ 74 z v ≡ 0ₕ∙ 74)
  detects g v boundary nz zero = Fund.At.detects 72 _ (λ eq → nz (sym (on-bottom (g j)) ∙ eq))
    (sym (D.On.reduction (λ k → coHomFun∙ _ H.map (g k)))
    ∙ sym (T.E.map-evaluation (R.pullback H.map) g T.third)
    ∙ cong (coHomFun∙ 75 H.map) (sym boundary)
    ∙ H.In.connecting-square ℤ/2 74 v
    ∙ cong (L.connecting .fst) zero ∙ IsGroupHom.pres1 (L.connecting .snd))
