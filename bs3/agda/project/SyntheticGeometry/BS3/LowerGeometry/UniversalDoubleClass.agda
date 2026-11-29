{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.UniversalDoubleClass where

-- The actual integral doubling kernel supplies the universal sign class.
-- A nullhomotopy would retract its order-two loop into the torsion-free
-- circle loop group.  This uses the literal native doubling kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism hiding (retract)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false; false≢true)
open import Cubical.Data.Int using (ℤ; pos; _+_; _·_; ·Comm; ·suc→0)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1 as Circle
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup; ≅Bool)
open import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer using (loop-group)
import SyntheticGeometry.Cellular.EMRecognition as Recognition
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K

private
  variable
    ℓ : Level

double-zero : (n : ℤ) → n + n ≡ pos 0 → n ≡ pos 0
double-zero n p = ·suc→0 n 1 (·Comm n (pos 2) ∙ p)

circle-torsion : (x : Circle.S¹) (p : x ≡ x) → p ∙ p ≡ refl → p ≡ refl
circle-torsion x = PT.rec
  (isPropΠ2 (λ p square → Circle.isGroupoidS¹ x x p refl))
  (λ q → subst (λ x → (p : x ≡ x) → p ∙ p ≡ refl → p ≡ refl) q at-base)
  (Circle.isConnectedS¹ x)
  where
  at-base : (p : Circle.base ≡ Circle.base) → p ∙ p ≡ refl → p ≡ refl
  at-base p square = isoFunInjective Circle.ΩS¹Isoℤ p refl
    (double-zero (Circle.winding p)
      (sym (Circle.winding-hom p p) ∙ cong Circle.winding square))

module FiberRetract {X : Type ℓ} (x : X) (f : X → X) (at-x : f x ≡ x)
  (null : (t : fiber f x) → x ≡ t .fst) where
  into : fiber f x → x ≡ x
  into t = sym at-x ∙ (cong f (null t) ∙ t .snd)
  back : x ≡ x → fiber f x
  back p = x , at-x ∙ p

  retract : (t : fiber f x) → back (into t) ≡ t
  retract (y , p) = ΣPathP (null (y , p) , toPathP
    (substInPaths f (λ _ → x) (null (y , p)) (at-x ∙ into (y , p))
      ∙ cong (sym (cong f (null (y , p))) ∙_) (sym (rUnit (at-x ∙ into (y , p))))
      ∙ cong (sym (cong f (null (y , p))) ∙_)
        (assoc at-x (sym at-x) (cong f (null (y , p)) ∙ p)
          ∙ cong (_∙ (cong f (null (y , p)) ∙ p)) (rCancel at-x)
          ∙ sym (lUnit _))
      ∙ assoc (sym (cong f (null (y , p)))) (cong f (null (y , p))) p
      ∙ cong (_∙ p) (lCancel (cong f (null (y , p)))) ∙ sym (lUnit p)))

retract-detects : {X Y : Type ℓ} (f : X → Y) (r : Y → X)
  (h : (x : X) → r (f x) ≡ x) {x : X} (p : x ≡ x)
  → cong f p ≡ refl → p ≡ refl
retract-detects f r h {x} p zero = invEq (congEquiv (compPathlEquiv (h x)))
  (homotopyNatural h p ∙ cong (_∙ h x) (cong (cong r) zero)
    ∙ sym (lUnit (h x)) ∙ rUnit (h x))

equiv-circle-torsion : {A : Type ℓ} (e : A ≃ Circle.S¹)
  (x : A) (p : x ≡ x) → p ∙ p ≡ refl → p ≡ refl
equiv-circle-torsion e x p square =
  invEq (congEquiv {x = p} {y = refl} (congEquiv {x = x} {y = x} e))
    (circle-torsion (e .fst x) (cong (e .fst) p)
      (sym (cong-∙ (e .fst) p p) ∙ cong (cong (e .fst)) square))

nonzero-through-equivalence : ∀ {ℓX ℓY ℓZ}
  {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (e : X ≃ Y) (f : Y → Z) (z : Z)
  → (((y : Y) → z ≡ f y) → Empty.⊥)
  → (((x : X) → z ≡ f (e .fst x)) → Empty.⊥)
nonzero-through-equivalence e f z nonzero null =
  nonzero (λ y → null (invEq e y) ∙ cong f (secEq e y))

private
  KernelLoops = loop-group (K.Kernel , K.origin) K.kernel-is-groupoid
  abstract
    sign-loops : GroupIso BoolGroup KernelLoops
    sign-loops = ≅Bool (equivToIso K.kernel-loops)
  module Model = Recognition.GroupoidModel BoolGroup (K.Kernel , K.origin)
    K.kernel-connected K.kernel-is-groupoid (isoToEquiv (sign-loops .fst))
    (IsGroupHom.pres· (sign-loops .snd)) using (classify; equivalence)

sign-kernel : (EM.EM₁ BoolGroup , EM.embase) ≃∙ (K.Kernel , K.origin)
sign-kernel = Model.equivalence

universal : EM.EM₁ BoolGroup → K.K
universal = fst ∘ Model.classify

private
  module Projection (null : (t : K.Kernel) → K.point ≡ t .fst) where
    module Ret = FiberRetract K.point K.double refl null using (into; back; retract)
    p : K.origin ≡ K.origin
    p = Iso.fun (sign-loops .fst) false
    square : p ∙ p ≡ refl
    square = sym (IsGroupHom.pres· (sign-loops .snd) false false)
      ∙ IsGroupHom.pres1 (sign-loops .snd)
    nontrivial : p ≡ refl → Empty.⊥
    nontrivial q = false≢true (isoFunInjective (sign-loops .fst) false true
      (q ∙ sym (IsGroupHom.pres1 (sign-loops .snd))))
    mapped : Ret.into K.origin ≡ Ret.into K.origin
    mapped = cong Ret.into p
    mapped-zero : mapped ≡ refl
    mapped-zero = equiv-circle-torsion {A = K.point ≡ K.point} (invEquiv K.loop-circle)
      (Ret.into K.origin) mapped
      (sym (cong-∙ Ret.into p p) ∙ cong (cong Ret.into) square)
    contradiction : Empty.⊥
    contradiction = nontrivial (retract-detects
      {X = K.Kernel} {Y = K.point ≡ K.point}
      Ret.into Ret.back Ret.retract {x = K.origin} p mapped-zero)

abstract
  kernel-projection-nonzero : ((t : K.Kernel) → K.point ≡ t .fst) → Empty.⊥
  kernel-projection-nonzero = Projection.contradiction

abstract
  nonzero : ((x : EM.EM₁ BoolGroup) → K.point ≡ universal x) → Empty.⊥
  nonzero = nonzero-through-equivalence
    {X = EM.EM₁ BoolGroup} {Y = K.Kernel} {Z = K.K}
    (sign-kernel .fst) fst K.point kernel-projection-nonzero
