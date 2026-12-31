{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CoefficientFibre where

-- The fibre of multiplication by r+1 on K(ℤ,n+2) has just one
-- homotopy group, in degree n+1, and it is killed by r+1.
-- This representation of a coefficient space keeps the map to
-- integral cohomology and its canonical nullhomotopy explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
import Cubical.HITs.SetTruncation as S

private module LastTruncation where
  -- For a connected (n+1)-type, it suffices to check a single top
  -- homotopy group to lower the truncation level by one.
  open import Cubical.Foundations.Isomorphism using (invIso)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  import Cubical.HITs.Truncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
  open import Cubical.Homotopy.Group.Base using (π; π'; Iso-πΩ-π; π'Gr≅πGr)

  private
    abstract
      drop : (n : ℕ) {X : Type₀} → isOfHLevel (2 + n) X →
        ((x : X) → isContr (π n (X , x))) → isOfHLevel (suc n) X
      drop zero {X} h c x y = cong (S.rec h (λ z → z))
        (isContr→isProp (c x) S.∣ x ∣₂ S.∣ y ∣₂)
      drop (suc n) {X} h c = isOfHLevelΩ→isOfHLevel n λ x → drop n (h x x) λ y →
        subst (λ Z → isContr (π n Z)) (isHomogeneousPath X refl y)
          (isOfHLevelRetractFromIso 0 (Iso-πΩ-π {A = X , x} n) (c x))

  abstract
    truncate : (n : ℕ) (X : Pointed₀) → isConnected 2 (typ X) → isOfHLevel (3 + n) (typ X) →
      isContr (π' (suc n) X) → isOfHLevel (2 + n) (typ X)
    truncate n X c h t = drop (suc n) h λ x → T.rec isPropIsContr
      (λ p → subst (λ y → isContr (π (suc n) (typ X , y))) p
        (isOfHLevelRetractFromIso 0 (invIso (fst (π'Gr≅πGr n X))) t))
      (fst (isConnectedPath 1 c (pt X) x))

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; sphereElim)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using
  (Kn→ΩKn+1; ΩKn+1→Kn; Iso-Kn-ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom;
   isConnectedKn; ΩKn+1→Kn-refl)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; 0ₕ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import StemSeven.JamesPowers using (mul; mulK; represented)
open import CellObstruction using (pointed)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import LoopMultiple

import DividedPowerStep
open S using (∣_∣₂)
open IsGroupHom

module At (n : ℕ) where
  d = 2 + n
  module A = LoopMultiple.On (coHomK-ptd (suc d))
  L = A.L
  e = Iso-Kn-ΩKn+1 d
  up = Kn→ΩKn+1 d
  down = ΩKn+1→Kn d

  abstract
    connected : isConnected (3 + n) (typ L)
    connected = isConnectedPath (3 + n) (isConnectedKn d) _ _

    level : isOfHLevel (4 + n) (typ L)
    level = isOfHLevelPath' (4 + n) (Tr.isOfHLevelTrunc (5 + n)) _ _

    power : (k : ℕ) (u : coHomK d) → fst (A.pow k) (up u) ≡ up (mulK k u)
    power zero u = sym (Kn→ΩKn+10ₖ d)
    power (suc k) u = cong (up u ∙_) (power k u) ∙ sym (Kn→ΩKn+1-hom d u _)

  private
    abstract
      below : isContr (π' (suc n) L)
      below = 1π' _ , S.elim (λ _ → S.isSetPathImplicit) λ f → sym (pointed f
        (T.map (λ h → pt L , funExt h) (Dim.sphere (suc n) (λ x → fst f x ≡ pt L)
          (λ _ → isConnectedPath d connected _ _))))

      above : isContr (π' (3 + n) L)
      above = 1π' _ , S.elim (λ _ → S.isSetPathImplicit) λ f → sym (pointed f T.∣ pt L ,
        funExt (sphereElim d {A = λ x → fst f x ≡ pt L}
          (λ x → isOfHLevelPath' (3 + n) level _ _) (snd f)) ∣₁)

  module For (r : ℕ) where
    p = suc r
    module V = A.By p
    module Q = V.Q
    F = V.W
    private
      abstract
        remove : (x : π' d L) → isInKer (Q.A→B (suc n)) x → x ≡ 1π' d
        remove = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _)) λ f t →
          let u = down ∘ fst f
              v = down ∘ fst (A.pow p) ∘ fst f
              w = S.map (λ z → down ∘ fst z)
              a : mul p ∣ u ∣₂ ≡ mul p (0ₕ d)
              a = represented d p u ∙ cong ∣_∣₂ (funExt λ s →
                  sym (Iso.ret e (mulK p (u s))) ∙ cong down
                    (sym (power p (u s)) ∙ cong (fst (A.pow p)) (Iso.sec e (fst f s))))
                ∙ cong w t ∙ cong ∣_∣₂ (funExt λ _ → ΩKn+1→Kn-refl d)
                ∙ sym (Cubical.Algebra.Group.ZAction.rUnitℤ·
                  (Cubical.ZCohomology.GroupStructure.coHomGr d (S₊ d)) (pos p))
          in pointed f (T.map (λ q → pt L , funExt λ s → sym (Iso.sec e (fst f s))
            ∙ cong up (funExt⁻ q s) ∙ Kn→ΩKn+10ₖ d)
            (Iso.fun S.PathIdTrunc₀Iso (DividedPowerStep.cancel d (Hⁿ-Sⁿ≅ℤ (suc n)) r _ _ a)))

        top : isContr (π' d F)
        top = 1π' _ , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
          sym (pres1 (snd (Q.B→fib (suc n)))) ∙ cong (fst (Q.B→fib (suc n)))
            (isContr→isProp above _ v) ∙ t })
          (Q.Ker-fib→A⊂Im-B→fib (suc n) x (remove _ (Q.Im-fib→A⊂Ker-A→B (suc n) _ T.∣ x , refl ∣₁)))

    abstract
      conn : isConnected d (typ F)
      conn = isConnectedFunCancel' (fst (A.pow p)) (λ _ → tt) d
        (isConnected→isConnectedFun _ connected)
        (isConnected→isConnectedFun _ (isConnectedSubtr d 1 connected)) (pt L)

      trunc : isOfHLevel (3 + n) (typ F)
      trunc = LastTruncation.truncate (suc n) F (isConnectedSubtr 2 n (subst (λ z → isConnected z (typ F)) (+-comm 2 n) conn))
        (isOfHLevelΣ (4 + n) level λ _ → isOfHLevelPath (4 + n) level _ _) top

      period : (x : π' (suc n) F) → pos p ℤ[ π'Gr n F ]· x ≡ 1π' _
      period x = T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (pos p ℤ[ π'Gr n F ]·_) (sym t) ∙ sym (homPresℤ· (Q.B→fib n) v (pos p))
          ∙ cong (fst (Q.B→fib n)) (sym (V.action (suc n) v))
          ∙ Q.Im-A→B⊂Ker-B→fib n _ T.∣ v , refl ∣₁ })
        (Q.Ker-fib→A⊂Im-B→fib n x (isContr→isProp below _ _))
