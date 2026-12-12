{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FourthThrough where

-- Every element of π₉(S⁷) factors through S⁸. Consequently all
-- its images in π₉(S⁴) vanish after four suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import StemSeven.LowerStableStems using (Fourth)
open import SuspendedEtaChain using (η₃; η₄)

module At (d n : ℕ) where
  A = S₊∙ (suc d)
  source = S₊∙ (suc n)
  E = suspMapπ'Hom {A = A} n
  Via : (m : ℕ) → π' (suc n) A → Type₀
  Via m x = T.∥ Σ[ a ∈ (S₊∙ (suc m) →∙ A) ] Σ[ b ∈ (source →∙ S₊∙ (suc m)) ]
    ST.∣ a ∘∙ b ∣₂ ≡ x ∥₁

module _ (d n m : ℕ) where
  abstract
    raise : (x : π' (suc n) (S₊∙ (suc d))) → At.Via d n m x →
      At.Via (suc d) (suc n) (suc m) (fst (At.E d n) x)
    raise x = T.map λ { (a , b , p) → suspMap m a , suspMap n b ,
      sym (cong ST.∣_∣₂ (suspend-composite-at m n a b)) ∙ cong (fst (At.E d n)) p }

    post : (r : ℕ) (q : S₊∙ (suc d) →∙ S₊∙ (suc r)) (x : π' (suc n) (S₊∙ (suc d))) →
      At.Via d n m x → At.Via r n m (fst (π'∘∙Hom n q) x)
    post r q x = T.map λ { (a , b , p) → q ∘∙ a , b ,
      cong ST.∣_∣₂ (∘∙-assoc q a b) ∙ cong (fst (π'∘∙Hom n q)) p }


module Four (n : ℕ) where
  E = compGroupHom (At.E 3 n) (compGroupHom (At.E 4 (1 + n))
    (compGroupHom (At.E 5 (2 + n)) (At.E 6 (3 + n))))
  abstract
    through : (m : ℕ) (x : π' (suc n) (S₊∙ 4)) → At.Via 3 n m x →
      At.Via 7 (4 + n) (4 + m) (fst E x)
    through m x p = raise 6 (3 + n) (3 + m) _ (raise 5 (2 + n) (2 + m) _
      (raise 4 (1 + n) (1 + m) _ (raise 3 n m x p)))

private
  start : (x : π' 5 (S₊∙ 3)) → At.Via 2 4 3 x
  start x = T.map (λ { (inl p) → const∙ _ _ , η₄ ,
                           cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))) ∙ sym p
                       ; (inr p) → η₃ , η₄ , sym p }) (five-three-choice x)

  step : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → ((x : π' (5 + k) (S₊∙ (3 + k))) → At.Via (2 + k) (4 + k) (3 + k) x)
      → ((x : π' (6 + k) (S₊∙ (4 + k))) → At.Via (3 + k) (5 + k) (4 + k) x)
  step k conn prev = ST.elim (λ _ → isProp→isSet T.squash₁) λ f → T.rec T.squash₁
    (λ { (g , p) → subst (At.Via (3 + k) (5 + k) (4 + k)) (cong ST.∣_∣₂ p)
      (raise (2 + k) (4 + k) (3 + k) ST.∣ g ∣₂ (prev ST.∣ g ∣₂)) })
    (isConnectedSuc→isSurjection {n = 0}
      (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f)

  abstract
    fourth-up : Fourth → isContr (π' 12 (S₊∙ 8))
    fourth-up c = 1π' 12 , ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _)
      (λ { (g , p) → sym (IsGroupHom.pres1 (snd (At.E 6 10)))
         ∙ cong (fst (At.E 6 10)) (isContr→isProp c _ ST.∣ g ∣₂) ∙ cong ST.∣_∣₂ p })
      (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 10 6) f)
    
    via-zero : Fourth → (x : π' 13 (S₊∙ 8)) → At.Via 7 12 11 x → x ≡ 1π' 13
    via-zero c x = T.rec (ST.squash₂ _ _) λ { (a , b , p) → sym p
      ∙ cong (ST.map (_∘∙ b)) (isContr→isProp (fourth-up c) ST.∣ a ∣₂ (1π' 12))
      ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))) }

abstract
  nine : (x : π' 9 (S₊∙ 7)) → At.Via 6 8 7 x
  nine = step 3 (3 , refl) (step 2 (2 , refl) (step 1 (1 , refl)
    (step 0 (0 , refl) start)))

  kill : Fourth → (x : π' 9 (S₊∙ 4)) → At.Via 3 8 7 x → isInKer (Four.E 8) x
  kill c x p = via-zero c _ (Four.through 8 7 x p)
