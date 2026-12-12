{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfLoopPowerDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; ·IdR)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; hom-botᵣ⁻)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
import CofiberLoopPower

-- Fix the orientation on the bottom loop power by its adjoint sphere map,
-- before introducing an extension or any geometric model of the total space.
module On (d n : ℕ) (h : S₊∙ (suc n) →∙ S₊∙ (suc d)) where
  private
    B = S₊∙ (suc d)
    module P = CofiberLoopPower.On n B h
    adj = botᵣIso {A = B} (suc d)
    idB = idfun∙ B
    idΣ = idfun∙ (S₊∙ (suc (suc d)))
    f = suspMap d idB
    deg = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc d))

  adjoint : ℕ → S₊∙ (suc (suc d)) →∙ S₊∙ (suc (suc d))
  adjoint k = Iso.fun adj (P.power k)

  private
    susp-id : f ≡ idΣ
    susp-id k .fst north = north
    susp-id k .fst south = merid (pt B) k
    susp-id k .fst (merid x i) = compPath-filler (merid x) (sym (merid (pt B))) (~ k) i
    susp-id k .snd = refl

    read : (k : ℕ) (x : typ B) → fst (Iso.inv adj (pinchMultiple k f)) x ≡ fst (P.power k) x
    read zero x i = doubleCompPath-filler refl refl refl (~ i)
    read (suc k) x = cong (λ m → fst m x) (hom-botᵣ⁻ {A = B} (suc d) f (pinchMultiple k f))
      ∙ cong₂ _∙_ (cong (λ m → fst m x) (Iso.ret adj (toSuspPointed B ∘∙ idB))) (read k x)

  abstract
    pointed-calibration : (k : ℕ) → adjoint k ≡ pinchMultiple k idΣ
    pointed-calibration k = cong (Iso.fun adj)
      (sym (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (read k))))
      ∙ Iso.sec adj (pinchMultiple k f) ∙ cong (pinchMultiple k) susp-id

    degree : (k : ℕ) → fst deg ST.∣ adjoint k ∣₂ ≡ pos k
    degree k = cong (λ g → fst deg ST.∣ g ∣₂) (pointed-calibration k)
      ∙ cong (fst deg) (sym (pinchMultiple-class (suc d) k idΣ))
      ∙ homPresℤ· deg ST.∣ idΣ ∣₂ (pos k)
      ∙ cong (pos k ℤ[ ℤGroup ]·_) (πₙ'Sⁿ≅ℤ-idfun∙ (suc d))
      ∙ sym (ℤ·≡· (pos k) (pos 1)) ∙ ·IdR (pos k)
