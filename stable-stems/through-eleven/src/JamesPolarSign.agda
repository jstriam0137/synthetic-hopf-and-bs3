{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesPolarSign where

-- Reflect every polar coordinate in the third James cell. Suspension
-- preserves the sign, and the join multiplies the three signs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed hiding (id)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; invIso; compIso; idIso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; negsuc; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere'; invSphere'≡; invSphere²)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (suspFun; north; south; merid)
open import Cubical.HITs.Sn.Degree using (degree; degree∥₂Iso; degreeSusp)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import GridSphereReflection using (reflection)
import JoinDegree as D

private
  abstract
    negative : (n : ℕ) → degree (suc (suc n)) invSphere ≡ negsuc 0
    negative n = cong (degree (suc (suc n))) (sym (funExt invSphere'≡) ∙ path)
      ∙ D.pointed (suc n) (-Π id)
      ∙ IsGroupHom.presinv (snd (πₙ'Sⁿ≅ℤ (suc n))) ST.∣ id ∣₂
      ∙ cong (GroupStr.inv (snd ℤGroup)) (πₙ'Sⁿ≅ℤ-idfun∙ (suc n))
      where
      id : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))
      id = idfun∙ _
      path : invSphere' ≡ fst (-Π id)
      path = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

    same : (n : ℕ) (f g : S₊ (suc n) → S₊ (suc n)) →
      degree (suc n) f ≡ degree (suc n) g → T.∥ f ≡ g ∥₁
    same n f g e = Iso.fun ST.PathIdTrunc₀Iso
      (isoFunInjective (degree∥₂Iso n) ST.∣ f ∣₂ ST.∣ g ∣₂ e)

e : S₊ 3 ≃ S₊ 3
e = isoToEquiv (iso invSphere invSphere (invSphere² 3) (invSphere² 3))

A = S₊ 3
K = J.join A A
T₃ = J.join A K

pair : K ≃ S₊ 7
pair = isoToEquiv (IsoSphereJoin 3 3)

chart : T₃ ≃ S₊ 11
chart = invEquiv (isoToEquiv (compIso (invIso (IsoSphereJoin 3 7))
  (J.Iso→joinIso idIso (invIso (IsoSphereJoin 3 3)))))

h : T₃ → T₃
h = J.join→ (fst e) (J.join→ (fst e) (fst e))

turn = fst chart ∘ h ∘ invEq chart

private
  abstract
    combine : (x y z : ℤ) → x ≡ y · z → z ≡ y · y → y ≡ negsuc 0 → x ≡ negsuc 0
    combine x y z u v w = u ∙ cong₂ _·_ w (v ∙ cong₂ _·_ w w)

    via-id : D.via (idEquiv A) (fst e) ≡ negsuc 0
    via-id = negative 1

    via-sign : (n : ℕ) {X : Type₀} (c : X ≃ S₊ (suc (suc n))) (f : X → X) →
      D.via c f ≡ negsuc 0 → T.∥ fst c ∘ f ∘ invEq c ≡ invSphere ∥₁
    via-sign n c f h = same (suc n) (fst c ∘ f ∘ invEq c) invSphere (h ∙ sym (negative n))

    sign : D.via chart h ≡ negsuc 0
    sign = combine (D.via chart h) (D.via (idEquiv A) (fst e))
      (D.via pair (J.join→ (fst e) (fst e)))
      (D.product 2 6 (idEquiv A) pair chart (fst e) (J.join→ (fst e) (fst e)))
      (D.product 2 2 (idEquiv A) (idEquiv A) pair (fst e) (fst e)) via-id

abstract
  bottom : T.∥ suspFun (fst e) ≡ fst reflection ∥₁
  bottom = same 3 (suspFun (fst e)) (fst reflection) (sym (degreeSusp 3 (fst e)) ∙ negative 1
    ∙ sym (cong (degree 4) (funExt invSphere'≡) ∙ negative 2))

  top : T.∥ turn ≡ invSphere ∥₁
  top = via-sign 9 chart h sign
