{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinParameters where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; lCancel; lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base as F using (Fin; weakenFin; fromℕ)
open import Cubical.Data.Sigma using (ΣPathP)

private
  variable
    ℓ : Level
    A : Type ℓ

cons : {n : ℕ} → A → (Fin n → A) → Fin (suc n) → A
cons a xs F.zero = a
cons a xs (F.suc i) = xs i

-- The order-preserving inclusion of the complement of a chosen vertex.
omit : {n : ℕ} → Fin (suc n) → Fin n → Fin (suc n)
omit {zero} i ()
omit {suc n} F.zero j = F.suc j
omit {suc n} (F.suc i) F.zero = F.zero
omit {suc n} (F.suc i) (F.suc j) = F.suc (omit i j)

module At {ℓ : Level} (B : Type ℓ) (b₀ : B) where
  Loop = b₀ ≡ b₀

  Parameters : ℕ → Type ℓ
  Parameters n = Σ[ b ∈ B ] (Fin (suc n) → b₀ ≡ b)

  Loops : ℕ → Type ℓ
  Loops n = Fin n → Loop

  adjacent : (n : ℕ) → Parameters n → Loops n
  adjacent n (b , p) i = p (weakenFin i) ∙ sym (p (F.suc i))

  prepend : {n : ℕ} → Loop → Parameters n → Parameters (suc n)
  prepend u (b , p) = b , cons (u ∙ p F.zero) p

  reconstruct : (n : ℕ) → Loops n → Parameters n
  reconstruct zero u = b₀ , λ _ → refl
  reconstruct (suc n) u = prepend (u F.zero) (reconstruct n (λ j → u (F.suc j)))

  private
    cancel-after : {x y z : B} (p : x ≡ y) (q : y ≡ z)
      → (p ∙ q) ∙ sym q ≡ p
    cancel-after p q = sym (assoc p q (sym q))
      ∙ cong (p ∙_) (rCancel q) ∙ sym (rUnit p)

    round-loops : (n : ℕ) (u : Loops n) (i : Fin n)
      → adjacent n (reconstruct n u) i ≡ u i
    round-loops zero u ()
    round-loops (suc n) u F.zero =
      cancel-after (u F.zero) (reconstruct n (λ j → u (F.suc j)) .snd F.zero)
    round-loops (suc n) u (F.suc i) =
      round-loops n (λ j → u (F.suc j)) i

    one-vertex : (v : Parameters 0) → (b₀ , (λ _ → refl)) ≡ v
    one-vertex (b , p) = path ∙ ΣPathP (refl , funExt agree)
      where
      q : Fin 1 → b₀ ≡ b
      q _ = p F.zero
      path : (b₀ , (λ _ → refl)) ≡ (b , q)
      path i = p F.zero i , λ _ j → p F.zero (i ∧ j)
      agree : (i : Fin 1) → q i ≡ p i
      agree F.zero = refl
      agree (F.suc ())

    round-paths : (n : ℕ) (v : Parameters n) → reconstruct n (adjacent n v) ≡ v
    round-paths zero = one-vertex
    round-paths (suc n) (b , p) =
      cong (prepend (p F.zero ∙ sym (p (F.suc F.zero))))
           (round-paths n (b , λ j → p (F.suc j)))
      ∙ ΣPathP (refl , funExt λ where
           F.zero → cancel-after (p F.zero) (sym (p (F.suc F.zero)))
           (F.suc i) → refl)

  chart : (n : ℕ) → Parameters n ≃ Loops n
  chart n = isoToEquiv (iso (adjacent n) (reconstruct n)
    (λ u → funExt (round-loops n u)) (round-paths n))

  delete : {n : ℕ} → Fin (suc (suc n)) → Parameters (suc n) → Parameters n
  delete i (b , p) = b , λ j → p (omit i j)

  face : {n : ℕ} → Fin (suc (suc n)) → Loops (suc n) → Loops n
  face {zero} i u ()
  face {suc n} F.zero u j = u (F.suc j)
  face {suc n} (F.suc i) u (F.suc j) = face i (λ k → u (F.suc k)) j
  face {suc n} (F.suc F.zero) u F.zero = u F.zero ∙ u (F.suc F.zero)
  face {suc n} (F.suc (F.suc i)) u F.zero = u F.zero

  compose-differences : {b : B} (p q r : b₀ ≡ b)
    → (p ∙ sym q) ∙ (q ∙ sym r) ≡ p ∙ sym r
  compose-differences p q r =
    sym (assoc p (sym q) (q ∙ sym r))
    ∙ cong (p ∙_) (assoc (sym q) q (sym r)
      ∙ cong (_∙ sym r) (lCancel q) ∙ sym (lUnit (sym r)))

  private
    face-at : (n : ℕ) (i : Fin (suc (suc n))) (v : Parameters (suc n)) (j : Fin n)
      → adjacent n (delete i v) j ≡ face i (adjacent (suc n) v) j
    face-at zero i v ()
    face-at (suc n) F.zero (b , p) j = refl
    face-at (suc n) (F.suc F.zero) (b , p) F.zero =
      sym (compose-differences (p F.zero) (p (F.suc F.zero)) (p (F.suc (F.suc F.zero))))
    face-at (suc n) (F.suc (F.suc i)) (b , p) F.zero = refl
    face-at (suc n) (F.suc i) (b , p) (F.suc j) =
      face-at n i (b , λ k → p (F.suc k)) j

  delete-chart : {n : ℕ} (i : Fin (suc (suc n))) (v : Parameters (suc n))
    → chart n .fst (delete i v) ≡ face i (chart (suc n) .fst v)
  delete-chart {n} i v = funExt (face-at n i v)

  first-face : (n : ℕ) (u : Loops (suc n)) (j : Fin n)
    → face F.zero u j ≡ u (F.suc j)
  first-face zero u ()
  first-face (suc n) u j = refl

  last-face : (n : ℕ) (u : Loops (suc n)) (j : Fin n)
    → face (fromℕ (suc n)) u j ≡ u (weakenFin j)
  last-face zero u ()
  last-face (suc n) u F.zero = refl
  last-face (suc n) u (F.suc j) = last-face n (λ k → u (F.suc k)) j

  interior-face : {n : ℕ} (i : Fin n) (u : Loops (suc n))
    → face (F.suc (weakenFin i)) u i ≡ u (weakenFin i) ∙ u (F.suc i)
  interior-face F.zero u = refl
  interior-face (F.suc i) u = interior-face i (λ k → u (F.suc k))
