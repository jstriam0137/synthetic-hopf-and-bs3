{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.BinaryAxialRestriction where

-- The actual two-by-two residue calculation closes the degree-two
-- axial restriction.  Its generators come from the universal sign
-- class, and all detection and completeness statements are produced.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import Cubical.Homotopy.Loopspace using (EH)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group; AbGroupStr)
import SyntheticGeometry.BS3.LowerGeometry.CohomologyClassGroup as C
import SyntheticGeometry.BS3.LowerGeometry.ConcreteWordResidues as N
import SyntheticGeometry.BS3.LowerGeometry.SignClassWords as V
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as Sign
import SyntheticGeometry.BS3.Octahedral.AxialCharacters as Axial
import SyntheticGeometry.BS3.FiniteExtensions.RelatorCoordinates as R

module Cohomology {ℓ : Level} (A : AbGroup ℓ) where
  private
    module Coeff = N.Coefficients A using
      (Z; Y; level-Y; connected-Y; coefficient; K; pair; cyclic; binary; axial; null-even)
    module Matrix = R.Components Coeff.coefficient using (mixed)
  L T U : Group ℓ
  L = AbGroup→Group (C.second (EM.EM₁ BoolGroup) A)
  T = AbGroup→Group (C.second (EM.EM₁ B.binary-octahedral-group) A)
  U = AbGroup→Group (C.second (EM.EM₁ S.Q16) A)
  private
    module U = GroupStr (U .snd)
    module UA = AbGroupStr (C.second (EM.EM₁ S.Q16) A .snd)
  parity : GroupHom L T
  parity = C.pull (EMP.inducedFun-EM₁ Sign.global-character) Coeff.Z
  axis : GroupHom L U
  axis = C.pull (EMP.inducedFun-EM₁ Sign.axial-character) Coeff.Z
  frame : GroupHom T U
  frame = C.pull (EMP.inducedFun-EM₁ S.q16-inclusion) Coeff.Z
  both : GroupHom L U
  both = C.pull (EMP.inducedFun-EM₁ Axial.global) Coeff.Z

  restriction : L .fst × T .fst → U .fst
  restriction (l , t) = U._·_ (U.inv (axis .fst l)) (frame .fst t)
  composed : (g : L .fst) → frame .fst (parity .fst g) ≡ both .fst g
  composed = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ f → cong ST.∣_∣₂ (funExt (λ x → cong f
      (sym (EMP.inducedFun-EM₁-comp S.q16-inclusion Sign.global-character x)))))

  alpha : Coeff.K .fst → L .fst
  alpha v = ST.∣ V.Parameter.pointed Coeff.Y Coeff.level-Y Coeff.connected-Y v .fst ∣₂
  beta : Coeff.K .fst → T .fst
  beta v = parity .fst (alpha v)

  private
    alpha-value : (v : Coeff.K .fst) → R.witness Coeff.cyclic (alpha v) v
    alpha-value v = V.Parameter.sign Coeff.Y Coeff.level-Y Coeff.connected-Y v
    beta-value : (v : Coeff.K .fst) → R.witness Coeff.binary (beta v) (sym v)
    beta-value v = V.Parameter.global Coeff.Y Coeff.level-Y Coeff.connected-Y v
    axis-value : (v : Coeff.K .fst) → R.witness Coeff.axial (axis .fst (alpha v)) (refl , v)
    axis-value v = V.Parameter.axial Coeff.Y Coeff.level-Y Coeff.connected-Y v
    both-value : (v : Coeff.K .fst) → R.witness Coeff.axial (both .fst (alpha v)) (v , sym v)
    both-value v = V.Parameter.parity Coeff.Y Coeff.level-Y Coeff.connected-Y v
    restriction-value : (s t : Coeff.K .fst)
      → R.witness Coeff.axial (restriction (alpha s , beta t)) (Matrix.mixed .fst (s , t))
    restriction-value s t = PT.rec PT.squash₁
      (λ w → subst (R.witness Coeff.axial (restriction (alpha s , beta t))) residue-path
        (subst (λ u → R.witness Coeff.axial u (t ∙ sym refl , sym t ∙ sym s)) class-path w))
      (R.difference Coeff.axial
        {g = both .fst (alpha t)} {h = axis .fst (alpha s)}
        {d = t , sym t} {e = refl , s} (both-value t) (axis-value s))
      where
      class-path : U._·_ (both .fst (alpha t)) (U.inv (axis .fst (alpha s)))
        ≡ restriction (alpha s , beta t)
      class-path = UA.+Comm (both .fst (alpha t)) (U.inv (axis .fst (alpha s)))
        ∙ cong (U._·_ (U.inv (axis .fst (alpha s)))) (sym (composed (alpha t)))
      residue-path : (t ∙ sym refl , sym t ∙ sym s) ≡ Matrix.mixed .fst (s , t)
      residue-path = ΣPathP (sym (rUnit t) , EH {A = Coeff.Y} 0 (sym t) (sym s))
    module Assembly = R.Assembly Coeff.coefficient L T U
      Coeff.cyclic Coeff.binary Coeff.axial alpha beta restriction
      alpha-value beta-value restriction-value Coeff.null-even using (axial-equivalence)

  equivalence : isEquiv restriction
  equivalence = Assembly.axial-equivalence
