{-# OPTIONS --safe --cubical --guardedness #-}
module LowerLineComparisons where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; module BoolReflection)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma
open import Cubical.HITs.RPn.Base using (2-EltType₀; Bool*)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.ZCohomology.GroupStructure using (coHomFun)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import Cubical.HITs.Truncation as Tr
import RankOne.CircleDelooping as C
import RankOne.Generator as Gen
import LowerCayleyDickson as CD
open import LowerProjectiveTowers using (module Real; module Complex; real-loops; complex-loops; real-total; complex-total)
open import ProjectiveLineClassifier using (module Line)

module R = Line 2-EltType₀ Bool*
module K = Line C.BU₁ C.point

real-base : Real.Stage.HP 1 ≃ S¹
real-base = compEquiv R.chart (compEquiv
  (isoToEquiv (S.congSuspIso (equivToIso (real-loops .fst)))) (isoToEquiv (invIso S.S¹IsoSuspBool)))

swap : Bool* ≡ Bool*
swap i = ua notEquiv i , isProp→PathP (λ j → PT.squash₁ {A = ua notEquiv j ≃ Bool}) (Bool* .snd) (Bool* .snd) i

sign-classifier : S¹ → 2-EltType₀
sign-classifier base = Bool*
sign-classifier (loop i) = swap i

private
  coded : Bool → Bool* ≡ Bool*
  coded true = refl
  coded false = swap
  sign-code : (s : Bool) → real-loops .fst .fst (coded s) ≡ s
  sign-code true = real-loops .snd
  sign-code false = cong not (uaβ notEquiv false)

  recover : (p : Bool* ≡ Bool*) → coded (real-loops .fst .fst p) ≡ p
  recover p = sym (retEq (real-loops .fst) (coded (real-loops .fst .fst p)))
    ∙ cong (invEq (real-loops .fst)) (sign-code (real-loops .fst .fst p))
    ∙ retEq (real-loops .fst) p

  band : (s : Bool) → coded s ≡ cong sign-classifier (cong S.SuspBool→S¹ (S.merid s))
  band true = refl
  band false = refl

  real-cap : (x : S.Susp R.Ω) → R.evaluate x ≡
    sign-classifier (S.SuspBool→S¹ (S.suspFun (real-loops .fst .fst) x))
  real-cap S.north = refl
  real-cap S.south = refl
  real-cap (S.merid p i) j = (sym (recover p) ∙ band (real-loops .fst .fst p)) j i

  evaluate-false : (X : 2-EltType₀) → (Bool* ≡ X) → X .fst
  evaluate-false X p = transport (cong fst p) false

  at-bool : isEquiv (evaluate-false Bool*)
  at-bool = compEquiv (invEquiv (Σ≡PropEquiv (λ _ → PT.squash₁)))
    (invEquiv BoolReflection.reflectEquiv) .snd

  evaluate-equiv : (X : 2-EltType₀) → isEquiv (evaluate-false X)
  evaluate-equiv X = PT.rec (isPropIsEquiv _)
    (λ e → subst (λ Y → isEquiv (evaluate-false Y)) (Σ≡Prop (λ _ → PT.squash₁) (ua (invEquiv e))) at-bool)
    (X .snd)

real-calibration : (z : Real.Stage.HP 1) → Real.Stage.classifier 1 z ≡ sign-classifier (real-base .fst z)
real-calibration z = sym (R.classifier z) ∙ real-cap (R.read z)

real-cover : (z : Real.Stage.HP 1) → Real.Stage.principal 1 z ≃ sign-classifier (real-base .fst z) .fst
real-cover z = compEquiv (evaluate-false (z .fst) , evaluate-equiv (z .fst))
  (pathToEquiv (cong fst (real-calibration z)))

sign-translation : Bool → Bool ≃ Bool
sign-translation true = idEquiv Bool
sign-translation false = notEquiv

sign-coordinate : (s t : Bool) → sign-translation s .fst t ≡
  CD.signIso .Iso.fun (CD.times (CD.signIso .Iso.inv s) (CD.signIso .Iso.inv t))
sign-coordinate true true = refl
sign-coordinate true false = refl
sign-coordinate false true = refl
sign-coordinate false false = refl

real-clutch : S.Susp Bool → Type₀
real-clutch S.north = Bool
real-clutch S.south = Bool
real-clutch (S.merid s i) = ua (sign-translation s) i

real-clutch-calibration : (z : S.Susp Bool) → real-clutch z ≡ sign-classifier (S.SuspBool→S¹ z) .fst
real-clutch-calibration S.north = refl
real-clutch-calibration S.south = refl
real-clutch-calibration (S.merid false i) = refl
real-clutch-calibration (S.merid true i) j = uaIdEquiv {A = Bool} j i

real-line-total : Real.Stage.Total 1 ≃ Σ S¹ (λ z → sign-classifier z .fst)
real-line-total = Σ-cong-equiv real-base real-cover

real-projection : S¹ → S¹
real-projection x = real-base .fst (Real.Stage.projection 1 (invEq (real-total 1) x))

real-over-base : (x : S¹) → fst (real-line-total .fst (invEq (real-total 1) x)) ≡ real-projection x
real-over-base x = refl

complex-base : Complex.Stage.HP 1 ≃ S₊ 2
complex-base = compEquiv K.chart (isoToEquiv (S.congSuspIso (equivToIso (complex-loops .fst))))

private
  loop-map : S.Susp K.Ω → C.BU₁
  loop-map S.north = C.point
  loop-map S.south = C.point
  loop-map (S.merid p i) = C.loop-at (invEq C.circle-loops p) i

  loop-read : (x : S.Susp K.Ω) → K.evaluate x ≡ loop-map x
  loop-read S.north = refl
  loop-read S.south = refl
  loop-read (S.merid p i) j = secEq C.circle-loops p (~ j) i

  complex-cap : (x : S.Susp K.Ω) → loop-map x ≡ Gen.sphere-classifier (S.suspFun (complex-loops .fst .fst) x)
  complex-cap S.north = refl
  complex-cap S.south = cong Tr.∣_∣ₕ (S.merid base)
  complex-cap (S.merid p i) j = Tr.∣ compPath-filler (S.merid (invEq C.circle-loops p)) (sym (S.merid base)) (~ j) i ∣ₕ

complex-calibration : (z : Complex.Stage.HP 1) → Complex.Stage.classifier 1 z ≡ Gen.sphere-classifier (complex-base .fst z)
complex-calibration z = sym (K.classifier z) ∙ loop-read (K.read z) ∙ complex-cap (K.read z)

complex-cover : (z : Complex.Stage.HP 1) → Complex.Stage.principal 1 z ≃ CD.H.Family (complex-base .fst z)
complex-cover z = compEquiv (pathToEquiv (cong C.Universal (complex-calibration z)))
  (invEquiv (CD.family (complex-base .fst z)))

complex-line-total : Complex.Stage.Total 1 ≃ Σ (S₊ 2) CD.H.Family
complex-line-total = Σ-cong-equiv complex-base complex-cover

complex-source : S₊ 3 ≃ S₊ 3
complex-source = compEquiv (invEquiv (complex-total 1)) (compEquiv complex-line-total CD.total-sphere)

complex-projection : S₊ 3 → S₊ 2
complex-projection x = complex-base .fst (Complex.Stage.projection 1 (invEq (complex-total 1) x))

complex-over-base : (x : S₊ 3) → CD.projection (complex-source .fst x) ≡ complex-projection x
complex-over-base x = cong fst (retEq CD.total-sphere (complex-line-total .fst (invEq (complex-total 1) x)))

complex-first-Chern : Gen.number (coHomFun 2 (λ x → Complex.Stage.classifier 1 (invEq complex-base x)) C.first-Chern) ≡ pos 1
complex-first-Chern = cong (λ f → Gen.number (coHomFun 2 f C.first-Chern))
  (funExt (λ x → complex-calibration (invEq complex-base x) ∙ cong Gen.sphere-classifier (secEq complex-base x)))
  ∙ Gen.universal-class-on-sphere
