{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunDetector where

-- The suspended smash coordinate on the whole relative fibre.
-- Its restriction along the connecting map ΩS⁴ → F is constant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; ⋀S; ⋀S∙)
open import Cubical.HITs.SmashProduct using (_⋀_)
open import Cubical.HITs.Susp using (toSuspPointed; suspFun; merid; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
import Cubical.Homotopy.Group.SuspensionMap
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import RelativeBottomAxes as A
import JamesRimPrimaryLift as J
import RelativeBottomCollapse as R
open import StemSeven.JamesFibre using (Map; Chart; module On)
open import StemSeven.JamesEtaLift using (attaching; module W)
open import StemSeven.EtaPre using (module With)
open import StemSeven.EightRunControl using (u)

X = S₊ 2
Z = S₊ 3
D = Ω (S₊∙ 6)
U = fst (toSuspPointed (S₊∙ 5))
M = S₊∙ 2 ⋀ S₊∙ 3
χ : X → Z → S₊ 5
χ x z = ⋀S 2 3 (P.inr (x , z))
At : X → Z → typ D
At x z = U (χ x z)

private
  base₅ : U (⋀S 2 3 (P.inl tt)) ≡ refl
  base₅ = cong U (snd (⋀S∙ 2 3)) ∙ snd (toSuspPointed (S₊∙ 5))

left : (x : X) → At x (ptSn 3) ≡ refl
left x = cong (U ∘ ⋀S 2 3) (sym (P.push (P.inl x))) ∙ base₅
right : (z : Z) → At (ptSn 2) z ≡ refl
right z = cong (U ∘ ⋀S 2 3) (sym (P.push (P.inr z))) ∙ base₅

Flat = (k : A.K) (z : Z) → At (fst (A.right (k , A.s₀))) z ≡ refl
private
  abstract
    vanish : (w : Z → X) → w (ptSn 3) ≡ ptSn 2 → suspFun w ≡ (λ _ → ptSn 3) →
      (x : Z) (z : Z) → At (w x) z ≡ refl
    vanish w ptw h x z = cong (_∙ sym (merid (ptSn 5)))
      (cong (cong (suspFun (λ y → χ y z))) (back h x)
        ∙ cong (λ y → merid (χ y z)) ptw) ∙ right z
      where
      back : (p : suspFun w ≡ (λ _ → ptSn 3)) (x : Z) → merid (w x) ≡ merid (w (ptSn 3))
      back p x = transport (λ i → cong (p (~ i)) (merid x) ≡ cong (p (~ i)) (merid (ptSn 3))) refl

flat : T.∥ Flat ∥₁
flat = T.map (λ p k z →
  let j = IsoSphereJoin 1 1
      y = Iso.fun j k
      eq = cong (λ l → fst (A.right (l , A.s₀))) (sym (Iso.ret j k)) ∙ attaching y
  in cong (λ a → At a z) eq ∙ vanish (fst W.w) (snd W.w)
    (cong fst (With.to-normal W.w ∙ p)) y z)
  (Iso.fun (ST.PathIdTrunc₀Iso {a = Cubical.Homotopy.Group.SuspensionMap.suspMap 2 W.w}
    {b = const∙ _ _}) W.square-suspends-to-zero)

product : X → A.North → typ J.Q.fib
product x p = P.inr x , p

module Build (q : Map) (s : Chart q) (h : Flat) where
  private
    e = fst (On.chart q s)
    r = invEq e ∘ fst (boundary q)
    unit : (z : Z) → r (u z) ≡ z
    unit z = retEq e z
    at-pt : r refl ≡ ptSn 3
    at-pt = cong r (sym (snd (toSuspPointed (S₊∙ 3)))) ∙ unit (ptSn 3)

  full : A.Full → typ D
  full (P.inl _) = refl
  full (P.inr (x , p)) = At x (r p)
  full (P.push a i) = h (fst a) (r (snd (A.right a))) (~ i)

  φ = full ∘ fst A.flatten
  on : (x : X) (z : Z) → φ (product x (u z)) ≡ At x z
  on x z = cong (At x) (unit z)
  axis : (x : X) → φ (fst J.bottom x) ≡ refl
  axis x = cong (At x) at-pt ∙ left x
  connecting : (p : A.North) → φ (product (ptSn 2) p) ≡ refl
  connecting p = right (r p)

  detect : R.C →∙ D
  fst detect (P.inl tt) = refl
  fst detect (P.inr y) = φ y
  fst detect (P.push x i) = axis x (~ i)
  snd detect = refl
