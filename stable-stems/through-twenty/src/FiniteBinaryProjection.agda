{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteBinaryProjection where

-- If the binary exponent is bounded, the power map is
-- invertible on its image. This gives a binary projection even
-- when the exponent of the odd summand is only merely known.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; _+_; zero; suc; _·_; _^_; ·-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft; ≤SumRight; ≤-refl; ≤-trans; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse; compose)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
import SmallPrimeTest as Test
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import PowerTorsion as P
open IsGroupHom

private
  module A = Test.Arithmetic
  power : (n : ℕ) → Inverse n 2 → (r : ℕ) → Inverse n (2 ^ r)
  power n t zero = inverse n 1 1 0 refl
  power n t (suc r) = compose t (power n t r)

module At {G : Group₀} (c : Comm G) (m : ℕ)
  (exponent : P.ExponentBound 2 (2 ^ m) G)
  (finite : T.∥ Σ[ n ∈ ℕ ] Killed (suc n) G ∥₁) where
  private
    module B = GroupStr (snd G)
    module V = GroupTheory G
    scale = Torsion.scale G c
    s = scale (2 ^ m)
    v = fst s
    Root : fst G → Type₀
    Root x = Σ[ z ∈ fst G ] T.∥ Σ[ i ∈ ℕ ] fst (scale i) (v x) ≡ z ∥₁ × (v z ≡ v x)

    abstract
      cancel : (k : ℕ) (u z : fst G) →
        fst (scale (2 ^ k)) u ≡ fst (scale (2 ^ k)) z → v u ≡ v z
      cancel k u z e = V.·CancelL (B.inv (v u)) (B.·InvL _ ∙ sym q
        ∙ pres· (snd s) (B.inv u) z ∙ cong (B._· v z) (presinv (snd s) u))
        where
        q : Period (2 ^ m) G (B.inv u B.· z)
        q = exponent k (B.inv u B.· z) (pres· (snd (scale (2 ^ k))) _ _
          ∙ cong (B._· fst (scale (2 ^ k)) z) (presinv (snd (scale (2 ^ k))) u ∙ cong B.inv e)
          ∙ B.·InvL _)

      only : (x : fst G) → isProp (Root x)
      only x (u , a , p) (z , b , q) = Σ≡Prop (λ _ → isProp× T.squash₁ (B.is-set _ _))
        (T.rec2 (B.is-set _ _) (λ { (t , h) (w , l) → sym h ∙ sym (homPresℤ· s x (pos t)) ∙ cancel (m + m) (fst (scale t) x) (fst (scale w) x)
          (power₂ _ ∙ cong v (homPresℤ· s x (pos t) ∙ h) ∙ p ∙ sym q
            ∙ cong v (sym l ∙ sym (homPresℤ· s x (pos w))) ∙ sym (power₂ _))
          ∙ homPresℤ· s x (pos w) ∙ l }) a b)
        where
        power₂ : (r : fst G) → fst (scale (2 ^ (m + m))) r ≡ v (v r)
        power₂ = P.scale-add 2 m m G

    module For (x : fst G) where
      y : ℕ → fst G
      y k = fst (scale (2 ^ k)) x
      abstract
        step : (k n : ℕ) → Period n G (y k) → Inverse n (2 ^ m) → Root x
        step k n p (i , t) = fst (scale i) (v x) , T.∣ i , refl ∣₁ , cancel k _ _
          (sym (homPresℤ· (scale i) (v x) (pos (2 ^ k)))
            ∙ cong (pos i ℤ[ G ]·_) (sym (homPresℤ· s x (pos (2 ^ k)))) ∙ t G (y k) p)
        find : (m n k : ℕ) → suc n ≤ m → Period (suc n) G (y k) → Root x
        find zero n k le _ = Empty.rec (¬-<-zero le)
        find (suc r) n k le p with A.result 2 n (A.two n)
        ... | inl (j , d , e) = find r j (suc k) (≤-trans d (pred-≤-pred le))
          (cong (pos (suc j) ℤ[ G ]·_) (multiply G x 2 (2 ^ k))
            ∙ sym (multiply G (y k) (suc j) 2)
            ∙ cong (λ z → pos z ℤ[ G ]· y k) (sym e) ∙ p)
        ... | inr t = step k (suc n) p (power (suc n) t m)

        root : Root x
        root = T.rec (only x) (λ { (n , t) → find (suc n) n 0 ≤-refl
          (cong (pos (suc n) ℤ[ G ]·_) (B.·IdR x) ∙ t x) }) finite

  project : fst G → fst G
  project x = x B.· B.inv (fst (For.root x))

  abstract
    order : (x : fst G) → Period (2 ^ m) G (project x)
    order x = pres· (snd s) x _
      ∙ cong (v x B.·_) (presinv (snd s) _ ∙ cong B.inv (snd (snd (For.root x)))) ∙ B.·InvR _

    preserves : {H : Group₀} (f : GroupHom G H) (x : fst G) →
      Period (2 ^ m) H (fst f x) → fst f (project x) ≡ fst f x
    preserves {H} f x t = pres· (snd f) x _
      ∙ cong (fst f x C.·_) (presinv (snd f) _ ∙ cong C.inv killed ∙ GroupTheory.inv1g H)
      ∙ C.·IdR _
      where
      module C = GroupStr (snd H)
      killed : fst f (fst (For.root x)) ≡ C.1g
      killed = T.rec (C.is-set _ _) (λ { (u , p) →
        cong (fst f) (sym p) ∙ homPresℤ· f (v x) (pos u)
          ∙ cong (pos u ℤ[ H ]·_) (homPresℤ· f x (pos (2 ^ m)) ∙ t) ∙ rUnitℤ· H _ }) (fst (snd (For.root x)))
