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

    module VacantStage (height : ℕ) (Previous : Region → Type ℓ → Type ℓ)
      (restrict : RestrictionOf Previous) (constant : ConstantsOf Previous) where

      private module W = CellAt height Previous restrict constant

      abstract
        discard : {Full : Type ℓ} (view : Full ≃ Σ (Previous U X) (W.Layer U {X = X})) →
          VacantRank height → isEquiv (λ c → fst (fst view c))
        discard view vacant = snd (compEquiv view (Σ-contractSnd λ s →
          vacantFields (λ p → rank p ≡ height) (Certificate U)
            (λ p r u → vacant p r (u p (reflexive p)))
            (λ p r u → Σ X (λ x → restrict (includeFaces u) {X = X} s ≡ constant (Below p) x))))
    discard1 : VacantRank 0 → isEquiv (lower1 {U = U} {X = X})
    discard1 = VacantStage.discard 0 Cochain0 res0 const0 (cochainView1 {X = X} U)
    discard2 : VacantRank 1 → isEquiv (lower2 {U = U} {X = X})
    discard2 = VacantStage.discard 1 Cochain1 res1 const1 (cochainView2 {X = X} U)
    discard3 : VacantRank 2 → isEquiv (lower3 {U = U} {X = X})
    discard3 = VacantStage.discard 2 Cochain2 res2 const2 (cochainView3 {X = X} U)
    discard4 : VacantRank 3 → isEquiv (lower4 {U = U} {X = X})
    discard4 = VacantStage.discard 3 Cochain3 res3 const3 (cochainView4 {X = X} U)
    discard5 : VacantRank 4 → isEquiv (lower5 {U = U} {X = X})
    discard5 = VacantStage.discard 4 Cochain4 res4 const4 (cochainView5 {X = X} U)
    discard6 : VacantRank 5 → isEquiv (lower6 {U = U} {X = X})
    discard6 = VacantStage.discard 5 Cochain5 res5 const5 (cochainView6 {X = X} U)
    discard7 : VacantRank 6 → isEquiv (lower7 {U = U} {X = X})
    discard7 = VacantStage.discard 6 Cochain6 res6 const6 (cochainView7 {X = X} U)
    discard8 : VacantRank 7 → isEquiv (lower8 {U = U} {X = X})
    discard8 = VacantStage.discard 7 Cochain7 res7 const7 (cochainView8 {X = X} U)
    discard9 : VacantRank 8 → isEquiv (lower9 {U = U} {X = X})
    discard9 = VacantStage.discard 8 Cochain8 res8 const8 (cochainView9 {X = X} U)
    discard10 : VacantRank 9 → isEquiv (lower10 {U = U} {X = X})
    discard10 = VacantStage.discard 9 Cochain9 res9 const9 (cochainView10 {X = X} U)
    discard11 : VacantRank 10 → isEquiv (lower11 {U = U} {X = X})
    discard11 = VacantStage.discard 10 Cochain10 res10 const10 (cochainView11 {X = X} U)
    discard12 : VacantRank 11 → isEquiv (lower12 {U = U} {X = X})
    discard12 = VacantStage.discard 11 Cochain11 res11 const11 (cochainView12 {X = X} U)
    discard13 : VacantRank 12 → isEquiv (lower13 {U = U} {X = X})
    discard13 = VacantStage.discard 12 Cochain12 res12 const12 (cochainView13 {X = X} U)
    discard14 : VacantRank 13 → isEquiv (lower14 {U = U} {X = X})
    discard14 = VacantStage.discard 13 Cochain13 res13 const13 (cochainView14 {X = X} U)
    discard15 : VacantRank 14 → isEquiv (lower15 {U = U} {X = X})
    discard15 = VacantStage.discard 14 Cochain14 res14 const14 (cochainView15 {X = X} U)
    discard16 : VacantRank 15 → isEquiv (lower16 {U = U} {X = X})
    discard16 = VacantStage.discard 15 Cochain15 res15 const15 (cochainView16 {X = X} U)
    discard17 : VacantRank 16 → isEquiv (lower17 {U = U} {X = X})
    discard17 = VacantStage.discard 16 Cochain16 res16 const16 (cochainView17 {X = X} U)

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

