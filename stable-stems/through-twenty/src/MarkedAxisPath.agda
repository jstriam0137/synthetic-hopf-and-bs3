{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedAxisPath where

-- Prescribe the fourth comparison on the free degree-51 axis.

open import Cubical.Foundations.Prelude

private module MarkedAxisRestriction where
  -- A comparison on the sphere fixes the path on the mod-two axis.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
  import Cubical.HITs.PropositionalTruncation as T
  open import SuspendedProjectiveClass using (K)
  import SphereReductionDomain
  import BinaryEqualityChoice
  open import Cubical.Foundations.HLevels using (isOfHLevelPath')
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import Cubical.HITs.Truncation as Tr
  import CoefficientPullback

  module I = SphereReductionDomain.At 50 using (Z; i; s)
  D = Ω (K 53)
  private
    module A = BinaryEqualityChoice.Along 51 I.s (CoefficientPullback.At.equivalence 49) using (choose)
    Choice : Pointed₀ → Type
    Choice C = (f g : K 51 →∙ C) → T.∥ f ≡ g ∥₁ →
      (f ∘∙ I.s) ∘∙ I.i ≡ (g ∘∙ I.s) ∘∙ I.i → f ≡ g
    abstract
      extend : (f g : I.Z →∙ K 52) → f ∘∙ I.i ≡ g ∘∙ I.i → f ≡ g
      extend f g e = →∙Homogeneous≡ (isHomogeneousEM 52) (funExt (Tr.elim
        (λ x → isOfHLevelPath' 53 (hLevelEM ℤ/2 52) (fst f x) (fst g x))
        (λ x j → fst (e j) x)))

      transfer : Choice (K 52)
      transfer f g e p = A.choose f g e (extend (f ∘∙ I.s) (g ∘∙ I.s) p)

  abstract
    choose : Choice D
    choose = subst Choice (EM≃ΩEM+1∙ {G = ℤ/2} 52) transfer

private module PathSection where
  -- A section through a chosen point lets us lift prescribed paths
  -- between components already known to meet.
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; rUnit)
  open import Cubical.Foundations.Path using (compPathrEquiv; compPathlEquiv)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq)
  import Cubical.HITs.PropositionalTruncation as T

  module At {A B : Type} (r : A → B) (s : B → A) (h : (b : B) → r (s b) ≡ b) where
    private
      abstract
        square : (b c : B) (p : b ≡ c) → cong r (cong s p) ≡ (h b ∙ p) ∙ sym (h c)
        square b c p = J (λ c p → cong r (cong s p) ≡ (h b ∙ p) ∙ sym (h c))
          (sym (rCancel (h b)) ∙ cong (_∙ sym (h b)) (rUnit (h b))) p

        loops : (a : A) (e : s (r a) ≡ a) → (p : r a ≡ r a) →
          Σ[ z ∈ (a ≡ a) ] cong r z ≡ p
        loops a e p = (sym e ∙ (cong s x ∙ e)) ,
          (cong-∙ r (sym e) (cong s x ∙ e)
            ∙ cong₂ _∙_ (refl {x = sym (cong r e)})
              (cong-∙ r (cong s x) e ∙ cong (_∙ cong r e) (square _ _ x))
            ∙ secEq iso p)
          where
          iso : (r a ≡ r a) ≃ (r a ≡ r a)
          iso = compEquiv (compPathlEquiv (h (r a))) (compEquiv (compPathrEquiv (sym (h (r a))))
            (compEquiv (compPathrEquiv (cong r e)) (compPathlEquiv (sym (cong r e)))))
          x : r a ≡ r a
          x = invEq iso p

    abstract
      lift-path : {a b : A} → s (r a) ≡ a → T.∥ a ≡ b ∥₁ →
        (p : r a ≡ r b) → T.∥ Σ[ q ∈ (a ≡ b) ] cong r q ≡ p ∥₁
      lift-path {a} {b} e u p = T.map adjust u
        where
        adjust : a ≡ b → Σ[ q ∈ (a ≡ b) ] cong r q ≡ p
        adjust q with loops a e (invEq (compPathrEquiv (cong r q)) p)
        ... | z , w = (z ∙ q) , (cong-∙ r z q ∙ cong (_∙ cong r q) w ∙ secEq (compPathrEquiv (cong r q)) p)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import MarkedSecondLayer using (K; H)
open import MarkedHighNull using (B; Z)
open import MarkedProbeRows using (target)
open import TowerProbeComparison using (d)
open MarkedAxisRestriction using (D; module I)

import MarkedEighthTrack

import PointwiseReduction
import Cubical.HITs.PropositionalTruncation as T

read : (B →∙ Ω H) → K 51 →∙ D
fst (read f) x t = fst f (pt Z , x) t (1 , tt)
snd (read f) u t = snd f u t (1 , tt)

private
  entry : (K 51 →∙ D) → typ B → (i : Fin 8) → typ (Ω (K (suc (d (3 + fst i)))))
  entry a y (0 , tt) j = fst target y j (0 , tt)
  entry a y (1 , tt) = fst a (snd y)
  entry a y (suc (suc i) , t) j = fst target y j (suc (suc i) , t)

  pin : (a : K 51 →∙ D) (i : Fin 8) → entry a (pt B) i ≡ refl
  pin a (0 , tt) u j = snd target u j (0 , tt)
  pin a (1 , tt) = snd a
  pin a (suc (suc i) , t) u j = snd target u j (suc (suc i) , t)

  insert : (K 51 →∙ D) → B →∙ Ω H
  fst (insert a) y t i = entry a y i t
  snd (insert a) u t i = pin a i u t

  module Fill = PathSection.At read insert (λ _ → refl) using (lift-path)

  abstract
    base : insert (read target) ≡ target
    base = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y u t i → at y i u t)
      where
      at : (y : typ B) (i : Fin 8) → entry (read target) y i ≡ (λ j → fst target y j i)
      at y (0 , tt) = refl
      at y (1 , tt) = refl
      at y (suc (suc i) , t) = refl

    right : (read target ∘∙ I.s) ∘∙ I.i ≡ const∙ _ _
    right = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      cong (cup-loop 52) (λ i → fst (PointwiseReduction.At.reduction 50 i) (fst I.i x))
      ∙ HopfInvariantOne.Geometry.CircleSuspensionStability.cup-loop-zero 52)

module Given {Y : Pointed₀} (j : B →∙ Y) (k : Y →∙ Ω H)
    (matches : T.∥ target ≡ k ∘∙ j ∥₁) where
  line = k ∘∙ j
  Null = j ∘∙ MarkedEighthTrack.i ≡ const∙ _ _
  abstract
    normalized : Null → read target ≡ read line
    normalized h = MarkedAxisRestriction.choose (read target) (read line) (T.map (cong read) matches)
      (right ∙ sym (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        cong (λ z t → fst k z t (1 , tt)) (λ i → fst (h i) x)
        ∙ (λ i t → snd k i t (1 , tt)))))

    obtain : (h : Null) → T.∥ Σ[ p ∈ (target ≡ line) ] cong read p ≡ normalized h ∥₁
    obtain h = Fill.lift-path base matches (normalized h)
