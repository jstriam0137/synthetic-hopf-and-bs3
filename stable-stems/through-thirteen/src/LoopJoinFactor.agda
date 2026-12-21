{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopJoinFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp∙; north; toSusp)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Whitehead using (joinTo⋁)

-- After mapping a wedge of suspensions to B, its Whitehead
-- attachment factors through the join of any model for ΩB with itself.
module Factor {ℓ : Level} {B : Pointed ℓ} {U : Type₀}
  (model : U ≃ typ (Ω B)) (X Y : Pointed₀)
  (c : (Susp∙ (typ X) ⋁∙ₗ Susp∙ (typ Y)) →∙ B) where

  private
    u = fst c (P.inl north)
    v = fst c (P.inr north)
    seam : u ≡ v
    seam = cong (fst c) (P.push tt)

    L : U ≃ (u ≡ u)
    L = subst (λ b → U ≃ (b ≡ b)) (sym (snd c)) model
    R : U ≃ (v ≡ v)
    R = subst (λ b → U ≃ (b ≡ b)) seam L

    left : typ X → u ≡ u
    left x = cong (fst c ∘ P.inl) (toSusp X x)
    right : typ Y → v ≡ v
    right y = cong (fst c ∘ P.inr) (toSusp Y y)

  toJoin : Jn.join (typ X) (typ Y) → Jn.join U U
  toJoin = Jn.join→ (invEq L ∘ left) (invEq R ∘ right)

  fromJoin : Jn.join U U → typ B
  fromJoin (Jn.inl _) = v
  fromJoin (Jn.inr _) = u
  fromJoin (Jn.push x y i) = (fst R y ∙∙ sym seam ∙∙ fst L x) i

  abstract
    factors : (t : Jn.join (typ X) (typ Y)) →
      fst c (joinTo⋁ {A = X} {B = Y} t) ≡ fromJoin (toJoin t)
    factors (Jn.inl _) = refl
    factors (Jn.inr _) = refl
    factors (Jn.push x y i) j = path j i
      where
      path : cong (fst c ∘ joinTo⋁ {A = X} {B = Y}) (Jn.push x y) ≡
        fst R (invEq R (right y)) ∙∙ sym seam ∙∙ fst L (invEq L (left x))
      path = cong-∙∙ (fst c) (λ i → P.inr (toSusp Y y i)) (sym (P.push tt)) (λ i → P.inl (toSusp X x i))
        ∙ cong₂ (λ (h : v ≡ v) (k : u ≡ u) → h ∙∙ sym seam ∙∙ k) (sym (secEq R (right y))) (sym (secEq L (left x)))

-- A factorization of the free underlying map suffices to transfer
-- an exponent, even when neither factor preserves a chosen basepoint.
module Transfer (n k : ℕ) {U : Pointed₀} (cu : isConnected 2 (typ U))
    (period : (x : π' (suc n) U) → pos k ℤ[ π'Gr n U ]· x ≡ 1π' (suc n)) where
  private
    at : (p : typ U) (x : π' (suc n) (typ U , p)) →
      pos k ℤ[ π'Gr n (typ U , p) ]· x ≡ 1π' (suc n)
    at p x = Tr.rec (S.squash₂ _ _) (λ t →
      subst (λ y → (v : π' (suc n) (typ U , y)) →
        pos k ℤ[ π'Gr n (typ U , y) ]· v ≡ 1π' (suc n)) t period x)
      (fst (isConnectedPath 1 cu (pt U) p))

  abstract
    through : ∀ {ℓ} {B : Pointed ℓ} (f : S₊∙ (suc n) →∙ B)
      (a : S₊ (suc n) → typ U) (b : typ U → typ B) →
      fst f ≡ b ∘ a → pos k ℤ[ π'Gr n B ]· ∣ f ∣₂ ≡ 1π' (suc n)
    through {B = B} f a b p =
      let x = a (ptSn (suc n))
          V = typ U , x
          u : S₊∙ (suc n) →∙ V
          u = a , refl
          v : V →∙ B
          v = b , sym (funExt⁻ p (ptSn (suc n))) ∙ snd f
          g = π'∘∙Hom n v
      in cong (pos k ℤ[ π'Gr n B ]·_) (cong ∣_∣₂
          (ΣPathP (p , subst-fst (fst f) p (snd f))))
        ∙ sym (homPresℤ· g ∣ u ∣₂ (pos k)) ∙ cong (fst g) (at x ∣ u ∣₂) ∙ pres1 (snd g)
      where
      subst-fst : (h : S₊ (suc n) → typ B) (q : h ≡ b ∘ a) (r : h (ptSn (suc n)) ≡ pt B) →
        PathP (λ i → q i (ptSn (suc n)) ≡ pt B) r (refl ∙ (sym (funExt⁻ q (ptSn (suc n))) ∙ r))
      subst-fst h q r = (λ i j → compPath-filler' (sym (funExt⁻ q (ptSn (suc n)))) r i j)
        ▷ lUnit _
