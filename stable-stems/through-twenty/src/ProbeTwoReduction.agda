{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeTwoReduction where
-- A specified integral lift for any class of degree two on either a
-- single complex projective space or its square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import AdamsTerms using (H)
open IsGroupHom

open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_; coHom≅coHomRed)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import Cubical.HITs.Truncation as Tr
open import TowerProbeBase using (module I; B)
import HopfInvariantOne.Geometry.InitialCoordinateParity as CP
import IntegralCupSection as Cup
import StablePrimitiveClass as Primitive

X = I.Z
private module A = CP.Sphere 0
module M = Cup.On X
module N = Cup.On B
private
  module W = Primitive.Split ℤ/2 2 1 1 {A = X} {B = X} (isConnectedKn 1) (isConnectedKn 1) (0 , refl)
    using (combine; l; p; q; r)
  module L = AbGroupStr (snd (H B 2))
  c : fst (H (S₊∙ 2) 2) ≃ Fin 2
  c = fst A.coefficient

  equivInjective : {x y : fst (H (S₊∙ 2) 2)} → fst c x ≡ fst c y → x ≡ y
  equivInjective {x} {y} q = sym (retEq c x) ∙ cong (invEq c) q ∙ retEq c y
  abstract
    detects : (x y : fst (H X 2)) → coHomFun∙ 2 I.i x ≡ coHomFun∙ 2 I.i y → x ≡ y
    detects = ST.elim2 (λ _ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ f g p →
      T.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM 2) (funExt (Tr.elim
          (λ x → isOfHLevelPath 4 (hLevelEM ℤ/2 2) _ _)
          (λ x i → fst (r i) x)))))
        (Iso.fun ST.PathIdTrunc₀Iso p)

    unit : fst c (coHomFun∙ 2 I.i ∣ I.s ∣₂) ≡ fone
    unit = cong (fst c) (I.reads ∙ sym (cong ∣_∣₂ (∘∙-idˡ A.I.fundamental))) ∙ A.identity-observation

    absent : fst c (coHomFun∙ 2 I.i (0ₕ∙ 2)) ≡ fzero
    absent = cong (fst c) (pres1 (snd (coHomHom∙ 2 I.i))) ∙ pres1 (snd A.coefficient)

    choose : (z : Fin 2) (x : fst (H X 2)) → fst c (coHomFun∙ 2 I.i x) ≡ z →
      M.Represents 0 (ST.map fst x)
    choose = ℤ/2-elim
      (λ x p → M.change (cong (ST.map fst) (detects (0ₕ∙ 2) x (equivInjective (absent ∙ sym p))))
        (M.zero-class 0))
      (λ x p → M.change (cong (ST.map fst) (detects ∣ I.s ∣₂ x (equivInjective (unit ∙ sym p))))
        (idfun∙ X , refl))

    from-one : (u : fst (H X 2)) → M.Represents 0 (ST.map fst u)
    from-one u = choose _ u refl

    pull : (f : B →∙ X) (u : fst (H X 2)) → N.Represents 0 (ST.map fst (coHomFun∙ 2 f u))
    pull f u = fst r ∘∙ f , cong (ST.map (λ h z → h (fst f z))) (snd r) ∙ natural u
      where
      r : M.Represents 0 (ST.map fst u)
      r = from-one u
      natural : (w : fst (H X 2)) →
        ST.map (λ h z → h (fst f z)) (ST.map fst w) ≡ ST.map fst (coHomFun∙ 2 f w)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

    pair : (u : fst (H B 2)) → N.Represents 0 (ST.map fst u)
    pair u = N.change (sum a b ∙ cong (ST.map fst) (sym (W.combine u _ _ refl refl)))
      (N.sum 0 (pull W.p (coHomFun∙ 2 W.l u)) (pull W.q (coHomFun∙ 2 W.r u)))
      where
      a b : fst (H B 2)
      a = coHomFun∙ 2 W.p (coHomFun∙ 2 W.l u)
      b = coHomFun∙ 2 W.q (coHomFun∙ 2 W.r u)
      sum : (x y : fst (H B 2)) → (_+ₕ_ {n = 2} {G = ℤ/2} (ST.map fst x) (ST.map fst y)) ≡ ST.map fst (x L.+ y)
      sum = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)

abstract
  one : (u : M.H 2) → M.Represents 0 u
  one u = M.change (retEq (fst (coHom≅coHomRed 1 ℤ/2 X)) u) (from-one (fst (fst (coHom≅coHomRed 1 ℤ/2 X)) u))

  two : (u : N.H 2) → N.Represents 0 u
  two u = N.change (retEq (fst (coHom≅coHomRed 1 ℤ/2 B)) u) (pair (fst (fst (coHom≅coHomRed 1 ℤ/2 B)) u))
