{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenPinch where

private
  module TriplePinch where
    -- Move degree three across two composable double suspensions.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (suspFun∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; ∙Π; ∙Π-rUnit)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import HigherStems.ScalarComposition using (degree)
    open import SuspendedClasses using (normalize)
    import HigherStems.Toda as Toda
    open import TodaThreeWord using (triple; pinch)
    import TodaThreeWord

    module InDimensions (i₀ i₁ i₂ : ℕ) where
      F = S₊∙ (suc (suc (suc i₁))) →∙ S₊∙ (suc (suc (suc i₀)))
      G = S₊∙ (suc (suc (suc i₂))) →∙ S₊∙ (suc (suc (suc i₁)))
      H = π'Gr (suc (suc (suc i₂))) (S₊∙ (suc (suc (suc i₀))))

      module Data (f : F) (g : G) (a : S₊∙ (suc (suc (suc i₀))) →∙ S₊∙ (suc (suc (suc i₀))))
        (b : S₊∙ (suc (suc (suc i₁))) →∙ S₊∙ (suc (suc (suc i₁)))) (c : S₊∙ (suc (suc (suc i₂))) →∙ S₊∙ (suc (suc (suc i₂)))) where
        module L = Toda.Bracket a f g
        module M = Toda.Bracket f b g
        module R = Toda.Bracket f g c
        Sum = Σ[ l ∈ L.Candidate ] Σ[ r ∈ R.Candidate ] Σ[ m ∈ M.Candidate ]
          fst m ≡ GroupStr._·_ (snd H) (fst l) (fst r)

      module At (f : F) (g : G) where
        open Data f g (degree (suc (suc i₀)) 3) (degree (suc (suc i₁)) 3) (degree (suc (suc i₂)) 3) public

      private
        abstract
          standard : (n : ℕ) → triple (S₊∙ (suc n)) ≡ degree (suc n) 3
          standard n = pinch (S₊∙ (suc n)) ∙ cong (∙Π u) (cong (∙Π u) (sym (∙Π-rUnit u)))
            where
            u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc n))
            u = idfun∙ _

      Spec : (f : F) (g : G) → (a : S₊∙ (suc (suc (suc i₀))) →∙ S₊∙ (suc (suc (suc i₀)))) →
        (b : S₊∙ (suc (suc (suc i₁))) →∙ S₊∙ (suc (suc (suc i₁)))) → (c : S₊∙ (suc (suc (suc i₂))) →∙ S₊∙ (suc (suc (suc i₂)))) → Type₀
      Spec f g a b c = Data.L.LeftNull f g a b c → Data.R.RightNull f g a b c → T.∥ Data.Sum f g a b c ∥₁

      module From (a : S₊∙ (suc i₁) →∙ S₊∙ (suc i₀)) (b : S₊∙ (suc i₂) →∙ S₊∙ (suc i₁)) where
        f = suspMap i₁ a
        g = suspMap i₂ b
        left = suspMap (suc i₁) f
        right = suspMap (suc i₂) g

        private
          u = suspFun∙ (fst f)
          v = suspFun∙ (fst g)
          module V = Data u v (triple (S₊∙ (suc (suc i₀)))) (triple (S₊∙ (suc (suc i₁)))) (triple (S₊∙ (suc (suc i₂))))

          module Witness (p : f ∘∙ g ≡ const∙ _ _) where
            t : (fst f ∘ fst g , refl) ≡ const∙ (S₊∙ (suc (suc i₂))) (S₊∙ (suc (suc i₀)))
            t = ΣPathP (refl , rUnit refl) ∙ p
            module P = TodaThreeWord.At (pt (S₊∙ (suc (suc i₂)))) (fst f) (fst g) t
            abstract
              choice : V.L.LeftNull → V.R.RightNull → V.Sum
              choice x y = V.L.from-choices C.left , V.R.from-choices C.right ,
                V.M.from-choices C.middle , cong ST.∣_∣₂ C.formula
                where
                module C = P.Choices x y

        abstract
          addition : ST.∣ f ∘∙ g ∣₂ ≡ 1π' (suc (suc i₂)) → Spec left right (degree (suc (suc i₀)) 3) (degree (suc (suc i₁)) 3) (degree (suc (suc i₂)) 3)
          addition q = transport (λ i → Spec (normalize (suc i₁) f i) (normalize (suc i₂) g i)
            (standard (suc i₀) i) (standard (suc i₁) i) (standard (suc i₂) i))
            (λ l r → T.map (λ p → Witness.choice p l r) (Iso.fun ST.PathIdTrunc₀Iso q))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos; ℤ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import BetaOne as B using (α₁)
import MarkedNullHopf
open ST using (∣_∣₂)

module P = TriplePinch.InDimensions 10 17 20

private
  module C = Chart 239 (Stem.G 7 3) (seventh-stem 3)
  pre = B.Coset.pre
  j = α₁ 15
  abstract
    hit : fst pre C.generator ≡ 1π' 22
    hit = cong (fst pre) (seventh-stem-at-one 3) ∙ MarkedNullHopf.left

    zero : (x : fst (Stem.G 7 3)) → fst pre x ≡ 1π' 22
    zero x = cong (fst pre) (sym (C.generates x)) ∙ homPresℤ· pre C.generator (pos n)
      ∙ cong (pos n ℤ[ B.Coset.G ]·_) hit
      ∙ rUnitℤ· B.Coset.G (pos n)
      where
      n : ℕ
      n = fst (invEq (fst (seventh-stem 3)) x)

    last : ∣ j ∘∙ degree 22 3 ∣₂ ≡ 1π' 23
    last = source-degree 22 3 j ∙ B.three 15

  module At (a : S₊∙ 18 →∙ S₊∙ 11) where
    module V = P.From a (α₁ 13)
    open V
    abstract
      sum : pos 3 ℤ[ Stem.G 7 4 ]· ∣ left ∣₂ ≡ 1π' 20 → T.∥ P.At.Sum left j ∥₁
      sum p = T.rec T.squash₁ (λ r → T.rec2 T.squash₁ (subst
        (λ g → P.Spec left g (degree 12 3) (degree 19 3) (degree 22 3)) r
        (addition (zero ∣ f ∣₂)))
        (Iso.fun ST.PathIdTrunc₀Iso (target-degree f 3 ∙ p))
        (Iso.fun ST.PathIdTrunc₀Iso last))
        (Iso.fun ST.PathIdTrunc₀Iso (cong (ST.map (suspMap 21)) (B.step 13) ∙ B.step 14))

  e = fst (Stem.step 7 2)
  e' = fst (Stem.step 7 3)
  Result : fst (Stem.G 7 4) → Type₀
  Result b = T.∥ Σ[ f ∈ P.F ] (∣ f ∣₂ ≡ b) × P.At.Sum f j ∥₁
  Law : fst (Stem.G 7 4) → Type₀
  Law b = pos 3 ℤ[ Stem.G 7 4 ]· b ≡ 1π' 20 → Result b
  abstract
    from : (x : fst (Stem.G 7 2)) → Law (fst e' (fst e x))
    from = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
      (λ a p → T.map (λ t → At.V.left a , refl , t) (At.sum a p))

abstract
  addition : (b : fst (Stem.G 7 4)) → pos 3 ℤ[ Stem.G 7 4 ]· b ≡ 1π' 20 →
    T.∥ Σ[ f ∈ P.F ] (∣ f ∣₂ ≡ b) × P.At.Sum f j ∥₁
  addition b = subst Law (cong (fst e') (secEq e (invEq e' b)) ∙ secEq e' b)
    (from (invEq e (invEq e' b)))
