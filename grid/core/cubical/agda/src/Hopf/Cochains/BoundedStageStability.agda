{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedStageStability where

-- Forgetting a vacuous rank is an equivalence of the actual cochain
-- records.  The explicit drop maps preserve constants by computation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_; _≤_; <≤-trans; <-irrefl)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Hopf.Cochains.TerminalField using (vacantFields)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Cochains.BoundedViews as Views

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module C = Cochains.Construction Cell proper inclusive weaken rank
  module V = Views.Construction Cell proper inclusive weaken rank
  open C
  open V

  module Target (U : Region) (X : Type ℓ) where

    RankBound : ℕ → Type ℓ
    RankBound n = (p : Cell) → U p → rank p < n

    VacantRank : ℕ → Type ℓ
    VacantRank n = (p : Cell) → rank p ≡ n → U p → Empty.⊥

    vacantAbove : {n k : ℕ} → RankBound n → n ≤ k → VacantRank k
    vacantAbove {n} bound comparison p r u =
      <-irrefl (<≤-trans (subst (λ m → m < n) r (bound p u)) comparison)

    abstract
      discard1 : VacantRank 0 → isEquiv (lower1 {U = U} {X = X})
      discard1 vacant = snd
        (compEquiv (cochainView1 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 0) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res0 (includeFaces u) {X = X} s ≡ const0 (Below p) x)))))

    abstract
      discard2 : VacantRank 1 → isEquiv (lower2 {U = U} {X = X})
      discard2 vacant = snd
        (compEquiv (cochainView2 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 1) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res1 (includeFaces u) {X = X} s ≡ const1 (Below p) x)))))

    abstract
      discard3 : VacantRank 2 → isEquiv (lower3 {U = U} {X = X})
      discard3 vacant = snd
        (compEquiv (cochainView3 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 2) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res2 (includeFaces u) {X = X} s ≡ const2 (Below p) x)))))

    abstract
      discard4 : VacantRank 3 → isEquiv (lower4 {U = U} {X = X})
      discard4 vacant = snd
        (compEquiv (cochainView4 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 3) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res3 (includeFaces u) {X = X} s ≡ const3 (Below p) x)))))

    abstract
      discard5 : VacantRank 4 → isEquiv (lower5 {U = U} {X = X})
      discard5 vacant = snd
        (compEquiv (cochainView5 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 4) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res4 (includeFaces u) {X = X} s ≡ const4 (Below p) x)))))

    abstract
      discard6 : VacantRank 5 → isEquiv (lower6 {U = U} {X = X})
      discard6 vacant = snd
        (compEquiv (cochainView6 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 5) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res5 (includeFaces u) {X = X} s ≡ const5 (Below p) x)))))

    abstract
      discard7 : VacantRank 6 → isEquiv (lower7 {U = U} {X = X})
      discard7 vacant = snd
        (compEquiv (cochainView7 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 6) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res6 (includeFaces u) {X = X} s ≡ const6 (Below p) x)))))

    abstract
      discard8 : VacantRank 7 → isEquiv (lower8 {U = U} {X = X})
      discard8 vacant = snd
        (compEquiv (cochainView8 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 7) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res7 (includeFaces u) {X = X} s ≡ const7 (Below p) x)))))

    abstract
      discard9 : VacantRank 8 → isEquiv (lower9 {U = U} {X = X})
      discard9 vacant = snd
        (compEquiv (cochainView9 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 8) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res8 (includeFaces u) {X = X} s ≡ const8 (Below p) x)))))

    abstract
      discard10 : VacantRank 9 → isEquiv (lower10 {U = U} {X = X})
      discard10 vacant = snd
        (compEquiv (cochainView10 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 9) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res9 (includeFaces u) {X = X} s ≡ const9 (Below p) x)))))

    abstract
      discard11 : VacantRank 10 → isEquiv (lower11 {U = U} {X = X})
      discard11 vacant = snd
        (compEquiv (cochainView11 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 10) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res10 (includeFaces u) {X = X} s ≡ const10 (Below p) x)))))

    abstract
      discard12 : VacantRank 11 → isEquiv (lower12 {U = U} {X = X})
      discard12 vacant = snd
        (compEquiv (cochainView12 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 11) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res11 (includeFaces u) {X = X} s ≡ const11 (Below p) x)))))

    abstract
      discard13 : VacantRank 12 → isEquiv (lower13 {U = U} {X = X})
      discard13 vacant = snd
        (compEquiv (cochainView13 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 12) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res12 (includeFaces u) {X = X} s ≡ const12 (Below p) x)))))

    abstract
      discard14 : VacantRank 13 → isEquiv (lower14 {U = U} {X = X})
      discard14 vacant = snd
        (compEquiv (cochainView14 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 13) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res13 (includeFaces u) {X = X} s ≡ const13 (Below p) x)))))

    abstract
      discard15 : VacantRank 14 → isEquiv (lower15 {U = U} {X = X})
      discard15 vacant = snd
        (compEquiv (cochainView15 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 14) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res14 (includeFaces u) {X = X} s ≡ const14 (Below p) x)))))

    abstract
      discard16 : VacantRank 15 → isEquiv (lower16 {U = U} {X = X})
      discard16 vacant = snd
        (compEquiv (cochainView16 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 15) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res15 (includeFaces u) {X = X} s ≡ const15 (Below p) x)))))

    abstract
      discard17 : VacantRank 16 → isEquiv (lower17 {U = U} {X = X})
      discard17 vacant = snd
        (compEquiv (cochainView17 {X = X} U)
          (Σ-contractSnd (λ s →
            vacantFields (λ p → rank p ≡ 16) (Certificate U)
              (λ p r u → vacant p r (u p (reflexive p)))
              (λ p r u → Σ X (λ x →
                res16 (includeFaces u) {X = X} s ≡ const16 (Below p) x)))))

    drop17to15 : Cochain17 U X → Cochain15 U X
    drop17to15 s = lower16 (lower17 (s))

    drop17to15Constant : (x : X)
      → drop17to15 (const17 U x) ≡ const15 U x
    drop17to15Constant x = refl

    abstract
      drop17to15IsEquiv : RankBound 15 → isEquiv drop17to15
      drop17to15IsEquiv bound = snd
        (compEquiv (lower17 , discard17 (vacantAbove bound (1 , refl)))
          (lower16 , discard16 (vacantAbove bound (0 , refl))))

    drop17to15Equiv : RankBound 15 → Cochain17 U X ≃ Cochain15 U X
    drop17to15Equiv bound = drop17to15 , drop17to15IsEquiv bound

    drop17to10 : Cochain17 U X → Cochain10 U X
    drop17to10 s = lower11 (lower12 (lower13 (lower14 (lower15 (lower16 (lower17 (s)))))))

    drop17to10Constant : (x : X)
      → drop17to10 (const17 U x) ≡ const10 U x
    drop17to10Constant x = refl

    abstract
      drop17to10IsEquiv : RankBound 10 → isEquiv drop17to10
      drop17to10IsEquiv bound = snd
        (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (lower17 , discard17 (vacantAbove bound (6 , refl)))
          (lower16 , discard16 (vacantAbove bound (5 , refl))))
          (lower15 , discard15 (vacantAbove bound (4 , refl))))
          (lower14 , discard14 (vacantAbove bound (3 , refl))))
          (lower13 , discard13 (vacantAbove bound (2 , refl))))
          (lower12 , discard12 (vacantAbove bound (1 , refl))))
          (lower11 , discard11 (vacantAbove bound (0 , refl))))

    drop17to10Equiv : RankBound 10 → Cochain17 U X ≃ Cochain10 U X
    drop17to10Equiv bound = drop17to10 , drop17to10IsEquiv bound

    drop17to9 : Cochain17 U X → Cochain9 U X
    drop17to9 s = lower10 (lower11 (lower12 (lower13 (lower14 (lower15 (lower16 (lower17 (s))))))))

    drop17to9Constant : (x : X)
      → drop17to9 (const17 U x) ≡ const9 U x
    drop17to9Constant x = refl

    abstract
      drop17to9IsEquiv : RankBound 9 → isEquiv drop17to9
      drop17to9IsEquiv bound = snd
        (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (lower17 , discard17 (vacantAbove bound (7 , refl)))
          (lower16 , discard16 (vacantAbove bound (6 , refl))))
          (lower15 , discard15 (vacantAbove bound (5 , refl))))
          (lower14 , discard14 (vacantAbove bound (4 , refl))))
          (lower13 , discard13 (vacantAbove bound (3 , refl))))
          (lower12 , discard12 (vacantAbove bound (2 , refl))))
          (lower11 , discard11 (vacantAbove bound (1 , refl))))
          (lower10 , discard10 (vacantAbove bound (0 , refl))))

    drop17to9Equiv : RankBound 9 → Cochain17 U X ≃ Cochain9 U X
    drop17to9Equiv bound = drop17to9 , drop17to9IsEquiv bound

    drop17to8 : Cochain17 U X → Cochain8 U X
    drop17to8 s = lower9 (lower10 (lower11 (lower12 (lower13 (lower14 (lower15 (lower16 (lower17 (s)))))))))

    drop17to8Constant : (x : X)
      → drop17to8 (const17 U x) ≡ const8 U x
    drop17to8Constant x = refl

    abstract
      drop17to8IsEquiv : RankBound 8 → isEquiv drop17to8
      drop17to8IsEquiv bound = snd
        (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (compEquiv (lower17 , discard17 (vacantAbove bound (8 , refl)))
          (lower16 , discard16 (vacantAbove bound (7 , refl))))
          (lower15 , discard15 (vacantAbove bound (6 , refl))))
          (lower14 , discard14 (vacantAbove bound (5 , refl))))
          (lower13 , discard13 (vacantAbove bound (4 , refl))))
          (lower12 , discard12 (vacantAbove bound (3 , refl))))
          (lower11 , discard11 (vacantAbove bound (2 , refl))))
          (lower10 , discard10 (vacantAbove bound (1 , refl))))
          (lower9 , discard9 (vacantAbove bound (0 , refl))))

    drop17to8Equiv : RankBound 8 → Cochain17 U X ≃ Cochain8 U X
    drop17to8Equiv bound = drop17to8 , drop17to8IsEquiv bound

