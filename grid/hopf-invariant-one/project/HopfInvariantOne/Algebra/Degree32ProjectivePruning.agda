{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree32ProjectivePruning where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Bool using (Bool; Bool→Type; true; false; _and_; _⊕_; if_then_else_; and-zeroʳ; true≢false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; lucas6)
open import HopfInvariantOne.Algebra.LucasParity using (lucas6-below64)
import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable as T
open T using (Exponents)
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
import HopfInvariantOne.Algebra.ThreeFactorPolynomialStep as P
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index

private
  sum-agrees : ∀ n f → F.total n f ≡ T.probe-sum n f
  sum-agrees zero f = refl
  sum-agrees (suc n) f = cong (f (suc n) ⊕_) (sum-agrees n f)
  all-zero : ∀ n f → (∀ j → j ≤ n → f j ≡ false) → F.total n f ≡ false
  all-zero zero f p = p 0 ≤-refl
  all-zero (suc n) f p = cong₂ _⊕_ (p (suc n) ≤-refl) (all-zero n f (λ j le → p j (≤-trans le ≤-sucℕ)))
  gated-sum : ∀ n b f → F.total n (λ j → b and f j) ≡ (if b then T.probe-sum n f else false)
  gated-sum n true f = sum-agrees n f
  gated-sum n false f = all-zero n (λ _ → false) (λ _ _ → refl)
  missed : ∀ m n → (m <ᵇ suc n) ≡ false → n < m
  missed m n no with splitℕ-< n m
  ... | inl lt = lt
  ... | inr le = Empty.rec (subst Bool→Type no (<→<ᵇ {m = m} {n = suc n} (suc-≤-suc le)))
  ne-bit : ∀ m n → n < m → (m ≡ᵇ n) ≡ false
  ne-bit m n lt = test (m ≡ᵇ n) (λ yes → <→≢ lt (sym (≡ᵇ→≡ {m = m} {n = n} yes)))
    where
    test : ∀ b → (Bool→Type b → Empty.⊥) → b ≡ false
    test false e = refl
    test true e = Empty.rec (e tt)
  overflow : ∀ (e d : Exponents) → Type₀
  overflow (a , b , c) (x , y , z) = (x < a) Cubical.Data.Sum.Base.⊎ ((y < b) Cubical.Data.Sum.Base.⊎ (z < c))
  increase : ∀ a b c j k l d → overflow (a , b , c) d → overflow (a + j , b + k , c + l) d
  increase a b c j k l (x , y , z) (inl h) = inl (<≤-trans h ≤SumLeft)
  increase a b c j k l (x , y , z) (inr (inl h)) = inr (inl (<≤-trans h ≤SumLeft))
  increase a b c j k l (x , y , z) (inr (inr h)) = inr (inr (<≤-trans h ≤SumLeft))
  match = T.match-exponents
  lost : ∀ is e d → overflow e d → P.expand is (λ x → match x d) e ≡ false
  lost [] (a , b , c) (x , y , z) (inl h) = cong (_and ((b ≡ᵇ y) and (c ≡ᵇ z))) (ne-bit a x h)
  lost [] (a , b , c) (x , y , z) (inr (inl h)) = cong ((a ≡ᵇ x) and_) (cong (_and (c ≡ᵇ z)) (ne-bit b y h)) ∙ and-zeroʳ _
  lost [] (a , b , c) (x , y , z) (inr (inr h)) = cong ((a ≡ᵇ x) and_) (cong ((b ≡ᵇ y) and_) (ne-bit c z h) ∙ and-zeroʳ _) ∙ and-zeroʳ _
  lost (i ∷ is) (a , b , c) d h = all-zero i _ λ j _ → all-zero (i ∸ j) _ λ k _ →
    let l = (i ∸ j) ∸ k ; bc = choose₂ b k and choose₂ c l in
    cong (choose₂ a j and_) (cong (bc and_) (lost is _ d (increase a b c j k l d h)) ∙ and-zeroʳ bc) ∙ and-zeroʳ _
  sub : ∀ i j k → (i ∸ j) ∸ k ≡ i ∸ (j + k)
  sub i zero k = refl
  sub zero (suc j) k = zero∸ k
  sub (suc i) (suc j) k = sub i j k
  gate : ∀ A B C a b c v → (A ≡ false → v ≡ false) → (B ≡ false → v ≡ false)
    → (C ≡ false → v ≡ false)
    → a and ((b and c) and v) ≡ (A and a) and (((B and b) and (C and c)) and v)
  gate A B C a b c false h k l = cong (a and_) (and-zeroʳ _) ∙ and-zeroʳ _
    ∙ sym (cong ((A and a) and_) (and-zeroʳ _) ∙ and-zeroʳ _)
  gate false B C a b c true h k l = Empty.rec (true≢false (h refl))
  gate true false C a b c true h k l = Empty.rec (true≢false (k refl))
  gate true true false a b c true h k l = Empty.rec (true≢false (l refl))
  gate true true true a b c true h k l = refl

Bounded : List ℕ → Type₀
Bounded [] = Unit
Bounded (i ∷ is) = (i < 64) × Bounded is

agrees : ∀ is → Bounded is → ∀ e d → P.expand is (λ x → match x d) e ≡ T.coefficient is e d
agrees [] bound e d = refl
agrees (i ∷ is) (hi , rest) (a , b , c) d@(x , y , z) =
  F.congruent i _ _ (λ j small → F.congruent (i ∸ j) _ _ (λ k le → term j k small le)
    ∙ gated-sum (i ∸ j) (T.allowed-step a j x) _) ∙ sum-agrees i _
  where
  old = P.expand is (λ e → match e d)
  term : ∀ j k → j ≤ i → k ≤ i ∸ j →
    let l = (i ∸ j) ∸ k ; h = i ∸ (j + k) in
    choose₂ a j and ((choose₂ b k and choose₂ c l) and old (a + j , b + k , c + l))
    ≡ T.allowed-step a j x and ((T.allowed-step b k y and T.allowed-step c h z)
        and T.coefficient is (a + j , b + k , c + h) d)
  term j k jle kle = gate A B C (choose₂ a j) (choose₂ b k) (choose₂ c l) (old v)
      (λ h → lost is v d (inl (missed _ _ h))) (λ h → lost is v d (inr (inl (missed _ _ h))))
      (λ h → lost is v d (inr (inr (missed _ _ h))))
    ∙ (λ t → (A and α t) and (((B and β t) and (C and γ t)) and agrees is rest v d t))
    ∙ cong (λ h → T.allowed-step a j x and ((T.allowed-step b k y and T.allowed-step c h z)
         and T.coefficient is (a + j , b + k , c + h) d)) (sub i j k)
    where
    l = (i ∸ j) ∸ k
    v = a + j , b + k , c + l
    A = (a + j) <ᵇ suc x
    B = (b + k) <ᵇ suc y
    C = (c + l) <ᵇ suc z
    α = sym (lucas6-below64 a j (<→<ᵗ (≤<-trans jle hi)))
    β = sym (lucas6-below64 b k (<→<ᵗ (≤<-trans (≤-trans kle (∸-≤ i j)) hi)))
    γ = sym (lucas6-below64 c l (<→<ᵗ (≤<-trans (≤-trans (∸-≤ (i ∸ j) k) (∸-≤ i j)) hi)))

schedules : ∀ w → Bounded (T.schedule w)
schedules w9-4-2-1 = (62 , refl) , (61 , refl) , (59 , refl) , (54 , refl) , tt
schedules w10-4-2 = (61 , refl) , (59 , refl) , (53 , refl) , tt
schedules w10-5-1 = (62 , refl) , (58 , refl) , (53 , refl) , tt
schedules w11-4-1 = (62 , refl) , (59 , refl) , (52 , refl) , tt
schedules w11-5 = (58 , refl) , (52 , refl) , tt
schedules w12-3-1 = (62 , refl) , (60 , refl) , (51 , refl) , tt
schedules w12-4 = (59 , refl) , (51 , refl) , tt
schedules w13-2-1 = (62 , refl) , (61 , refl) , (50 , refl) , tt
schedules w13-3 = (60 , refl) , (50 , refl) , tt
schedules w14-2 = (61 , refl) , (49 , refl) , tt
schedules w15-1 = (62 , refl) , (48 , refl) , tt
schedules w16 = (47 , refl) , tt
