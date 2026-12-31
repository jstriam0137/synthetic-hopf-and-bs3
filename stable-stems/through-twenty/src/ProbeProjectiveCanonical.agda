{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeProjectiveCanonical where

-- A representative of the fourth coordinate detectable on the
-- projective test. The two coefficients are removed together.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Bool using (Bool)
import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)

private module ProbeProjectiveRetraction where
  -- Map the two invisible directions back to the integral parameter.
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom

  open import TowerProbeComparison using (module I; c)
  open import TowerProbe using (G)
  open import ProbeWideMark using (W; π)
  open import ProbeR43Primary using (source)
  open import ProbeR43Letters using (u′; v′)
  open import ProbeProjectiveSignals using (parameter)
  open import ProbeR43Complement using (agrees₂; mono₂; second)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  import ProbeColumnAdem as B
  import ProbeInputAlong
  import ProbeProjectiveCoordinates as C
  import BinarySectionPair
  import R43IntegralSpan

  into : AbGroupHom (H I.Z 54) (H G 54)
  into = compGroupHom (coHomHom∙ 54 c) second
  abstract
    along : (z : fst (H I.Z 54)) → coHomFun∙ 54 source (fst into z) ≡ coHomFun∙ 54 parameter z
    along z = agrees₂ (coHomFun∙ 54 c z) ∙ Exact.Functor.compose ℤ/2 54 π c z
  private
    module A = AbGroupStr (snd (H I.Z 54))
    module V = AbGroupStr (snd (H W 54))
    module U = AbGroupStr (snd (H G 54))
    abstract
      x : fst into u′ ≡ C.u
      x = isInjective→isMono (coHomHom∙ 54 source) mono₂ {x = fst into u′} {y = C.u}
        (along u′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54)
          (funExt λ w → sym (cong (Sq⁺ 51 3) (fst (snd (ProbeInputAlong.low (fst π w) (snd w))))
            ∙ B.three-four (fst I.s (fst parameter w))))))
      y : fst into v′ ≡ C.w
      y = isInjective→isMono (coHomHom∙ 54 source) mono₂ {x = fst into v′} {y = C.w}
        (along v′ ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54)
          (funExt λ w → sym (cong (Sq⁺ 53 1) (snd (snd (ProbeInputAlong.low (fst π w) (snd w))))
            ∙ B.first-four (Sq⁺ 47 2 (fst I.s (fst parameter w)))))))
    module E = BinarySectionPair.Along (At.red-two I.Z 54) idGroupHom into u′ v′ C.r C.s
      (cong (fst C.r) x ∙ C.ru) (cong (fst C.r) y ∙ C.rw)
      (cong (fst C.s) x ∙ C.su) (cong (fst C.s) y ∙ C.sw) using (fixes₁; fixes₂; s; source)
    module All = R43IntegralSpan.Degree54 E.source E.fixes₁ E.fixes₂ using (all)

  abstract
    back : AbGroupHom (H G 54) (H I.Z 54)
    back = E.s
    retract : (z : fst (H I.Z 54)) → fst back (fst into z) ≡ z
    retract = All.all

open IsGroupHom

open import Cubical.Foundations.HLevels using (isPropΣ)
open import TowerProbeComparison using (module I)
open import TowerProbe using (G)
open import ProbeWideMark using (W)
open import ProbeR43Fibre using (τ; ι)
open import ProbeR43Primary using (source)
open import FibreBinaryBoundary using (scale)
open import ProbeR43NormalForm using (Form; unique; β)
open import ProbeProjectiveRestriction using (restrict)
open import ProbeProjectiveSignals using (parameter)
open ProbeProjectiveRetraction using (into; back; along; retract)
open import ProbeProjectiveLow using (kernel54)

A = fst (H W 53)
B = fst (H W 54)
Z = fst (H I.Z 54)
image : Z → B
image = coHomFun∙ 54 parameter

ClearAt : A → B → Type
ClearAt a b = Σ[ h ∈ Form a b ] fst back (fst (snd (fst h))) ≡ 0ₕ∙ 54

module At-map (a : A) (b : B) where
  read : Form a b → Z
  read h = fst back (fst (snd (fst h)))
  Clear = Σ[ h ∈ Form a b ] read h ≡ 0ₕ∙ 54
  private
    module V = AbGroupStr (snd (H W 54))
    module C = AbGroupStr (snd (H I.Z 54))
    abstract
      plus : (z : Z) (y : fst (H G 54)) (i j : Bool) →
        β (y +ₕ∙ fst into z) j i ≡ β y j i +ₕ∙ image z
      plus z y i j = cong (V._+ t)
          (pres· (snd (coHomHom∙ 54 source)) y (fst into z) ∙ cong (x +ₕ∙_) (along z))
        ∙ sym (V.+Assoc _ _ _) ∙ cong (x +ₕ∙_) (V.+Comm _ _) ∙ V.+Assoc _ _ _
        where
        x : B
        x = coHomFun∙ 54 source y
        t : B
        t = scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι i
    move : (z : Z) → Form a b → Form a (b +ₕ∙ image z)
    move z ((x , y , i , j) , p , q) = (x , y +ₕ∙ fst into z , i , j) , p ,
      plus z y i j ∙ cong (_+ₕ∙ image z) q
  abstract
    prop : isProp Clear
    prop = isPropΣ (unique a b) (λ _ → squash₂ _ _)
    adjust : (h : Form a b) → Σ[ z ∈ Z ] ClearAt a (b +ₕ∙ image z)
    adjust h = read h , move (read h) h ,
      (pres· (snd back) (fst (snd (fst h))) (fst into (read h))
        ∙ cong (read h +ₕ∙_) (retract (read h)) ∙ At.red-two I.Z 54 (read h))

    same : Clear → (b′ : B) → ClearAt a b′ →
      coHomFun∙ 54 restrict b ≡ coHomFun∙ 54 restrict b′ → b ≡ b′
    same (h , p) b′ (h′ , p′) e = T.rec (squash₂ b b′) step
      (kernel54 (b +ₕ∙ b′) (pres· (snd (coHomHom∙ 54 restrict)) b b′
        ∙ cong (_+ₕ∙ coHomFun∙ 54 restrict b′) e ∙ At.red-two _ 54 _))
      where
      step : Σ[ z ∈ Z ] image z ≡ b +ₕ∙ b′ → b ≡ b′
      step (z , d) = sym (V.+IdR b) ∙ cong (b +ₕ∙_) (sym (cong image zero′
        ∙ pres1 (snd (coHomHom∙ 54 parameter)))) ∙ path
        where
        path : b +ₕ∙ image z ≡ b′
        path = cong (b +ₕ∙_) d ∙ V.+Assoc _ _ _
          ∙ cong (_+ₕ∙ b′) (At.red-two W 54 b) ∙ V.+IdL b′
        info : (t : B) → Form a t → Z
        info t s = fst back (fst (snd (fst s)))
        zero′ : z ≡ 0ₕ∙ 54
        zero′ = sym (C.+IdL z) ∙ cong₂ C._+_ (sym p) (sym (retract z))
          ∙ sym (pres· (snd back) (fst (snd (fst h))) (fst into z))
          ∙ cong (λ r → info (fst r) (snd r))
            (Cubical.Data.Sigma.Σ≡Prop {B = Form a} (unique a)
              {u = b +ₕ∙ image z , move z h} {v = b′ , h′} path) ∙ p′
