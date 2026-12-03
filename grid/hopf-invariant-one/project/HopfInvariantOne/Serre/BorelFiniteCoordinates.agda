{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.BorelFiniteCoordinates where

-- The two actual axes of the tabulated finite model: ordinary natural
-- exponents for the polynomial axis and Boolean exponents for the
-- squarefree axis, with their exact weighted degree in each case.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List using (List; []; _∷_)
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin)
import HopfInvariantOne.Serre.BorelInitialWords as W
import HopfInvariantOne.Serre.BorelModelBasis as B
import HopfInvariantOne.Serre.BorelModelSequence as M

list : ∀ k → (F.Fin k → ℕ) → List ℕ
list zero a = []
list (suc k) a = a F.zero ∷ list k (λ i → a (F.suc i))

bit : Bool → ℕ → ℕ
bit false a = 0
bit true a = a
polynomial-weight : ∀ k → (F.Fin k → ℕ) → (F.Fin k → ℕ) → ℕ
polynomial-weight k a m = sumFin k λ i → m i · suc (suc (a i))
squarefree-weight : ∀ k → (F.Fin k → ℕ) → (F.Fin k → Bool) → ℕ
squarefree-weight k a b = sumFin k λ i → bit (b i) (suc (a i))

write : ∀ k a → (F.Fin k → ℕ) → (F.Fin k → Bool) → W.Word (list k a)
write zero a m b = tt
write (suc k) a m b = (m F.zero , b F.zero) , write k (λ i → a (F.suc i)) (λ i → m (F.suc i)) (λ i → b (F.suc i))
powers : ∀ k a → W.Word (list k a) → F.Fin k → ℕ
powers (suc k) a (h , z) F.zero = h .fst
powers (suc k) a (h , z) (F.suc i) = powers k (λ j → a (F.suc j)) z i
bits : ∀ k a → W.Word (list k a) → F.Fin k → Bool
bits (suc k) a (h , z) F.zero = h .snd
bits (suc k) a (h , z) (F.suc i) = bits k (λ j → a (F.suc j)) z i

write-degree : ∀ k a m b → W.coord (list k a) (write k a m b) ≡ (polynomial-weight k a m , squarefree-weight k a b)
write-degree zero a m b = refl
write-degree (suc k) a m b = cong (M.add (M.atom 0 (a F.zero) (suc (a F.zero)) (m F.zero , b F.zero)))
  (write-degree k tailA tailM tailB) ∙ finish (b F.zero)
  where
  tailA = λ i → a (F.suc i)
  tailM = λ i → m (F.suc i)
  tailB = λ i → b (F.suc i)
  finish : ∀ h → M.add (M.atom 0 (a F.zero) (suc (a F.zero)) (m F.zero , h))
    (polynomial-weight k tailA tailM , squarefree-weight k tailA tailB)
    ≡ (m F.zero · suc (suc (a F.zero)) + polynomial-weight k tailA tailM ,
       bit h (suc (a F.zero)) + squarefree-weight k tailA tailB)
  finish false = refl
  finish true = refl

powers-write : ∀ k a m b i → powers k a (write k a m b) i ≡ m i
powers-write (suc k) a m b F.zero = refl
powers-write (suc k) a m b (F.suc i) = powers-write k (λ j → a (F.suc j)) (λ j → m (F.suc j)) (λ j → b (F.suc j)) i
bits-write : ∀ k a m b i → bits k a (write k a m b) i ≡ b i
bits-write (suc k) a m b F.zero = refl
bits-write (suc k) a m b (F.suc i) = bits-write k (λ j → a (F.suc j)) (λ j → m (F.suc j)) (λ j → b (F.suc j)) i

bottom-back : ∀ k a z → write k a (powers k a z) (λ _ → false) ≡ W.bottom (list k a) z
bottom-back zero a tt = refl
bottom-back (suc k) a (h , z) = cong ((h .fst , false) ,_) (bottom-back k (λ j → a (F.suc j)) z)
left-back : ∀ k a z → write k a (λ _ → 0) (bits k a z) ≡ W.left (list k a) z
left-back zero a tt = refl
left-back (suc k) a (h , z) = cong ((0 , h .snd) ,_) (left-back k (λ j → a (F.suc j)) z)
no-bits : ∀ k a → squarefree-weight k a (λ _ → false) ≡ 0
no-bits zero a = refl
no-bits (suc k) a = no-bits k (λ i → a (F.suc i))
no-powers : ∀ k a → polynomial-weight k a (λ _ → 0) ≡ 0
no-powers zero a = refl
no-powers (suc k) a = no-powers k (λ i → a (F.suc i))

module At (k : ℕ) (a : F.Fin k → ℕ) where
  Index = B.At.Index 0 (list k a)
  Bottom : ℕ → Type₀
  Bottom p = Σ[ m ∈ (F.Fin k → ℕ) ] polynomial-weight k a m ≡ p
  Left : ℕ → Type₀
  Left q = Σ[ b ∈ (F.Fin k → Bool) ] squarefree-weight k a b ≡ q
  to-bottom : ∀ p → Bottom p → Index (p , 0)
  to-bottom p (m , e) = write k a m (λ _ → false) , write-degree k a m (λ _ → false) ∙ ΣPathP (e , no-bits k a)
  from-bottom : ∀ p → Index (p , 0) → Bottom p
  from-bottom p (z , e) = powers k a z , cong fst (sym (write-degree k a (powers k a z) (λ _ → false))
    ∙ cong (W.coord _) (bottom-back k a z ∙ W.bottom-fixed _ z (cong snd e)) ∙ e)
  bottom-equiv : ∀ p → Bottom p ≃ Index (p , 0)
  bottom-equiv p = isoToEquiv (iso (to-bottom p) (from-bottom p)
    (λ z → Σ≡Prop (λ _ → isSet× isSetℕ isSetℕ _ _) (bottom-back k a (z .fst) ∙ W.bottom-fixed _ (z .fst) (cong snd (z .snd))))
    (λ m → Σ≡Prop (λ _ → isSetℕ _ _) (funExt (powers-write k a (m .fst) (λ _ → false)))))
  to-left : ∀ q → Left q → Index (0 , q)
  to-left q (b , e) = write k a (λ _ → 0) b , write-degree k a (λ _ → 0) b ∙ ΣPathP (no-powers k a , e)
  from-left : ∀ q → Index (0 , q) → Left q
  from-left q (z , e) = bits k a z , cong snd (sym (write-degree k a (λ _ → 0) (bits k a z))
    ∙ cong (W.coord _) (left-back k a z ∙ W.left-fixed _ z (cong fst e)) ∙ e)
  left-equiv : ∀ q → Left q ≃ Index (0 , q)
  left-equiv q = isoToEquiv (iso (to-left q) (from-left q)
    (λ z → Σ≡Prop (λ _ → isSet× isSetℕ isSetℕ _ _) (left-back k a (z .fst) ∙ W.left-fixed _ (z .fst) (cong fst (z .snd))))
    (λ m → Σ≡Prop (λ _ → isSetℕ _ _) (funExt (bits-write k a (λ _ → 0) (m .fst)))))
