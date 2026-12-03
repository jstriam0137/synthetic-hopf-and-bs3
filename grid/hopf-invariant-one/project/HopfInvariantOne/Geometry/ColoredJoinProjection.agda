{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomFun; coHomHom)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton using (skeleton; Stage; step)
open import HopfInvariantOne.Geometry.ColoredJoinFullStage
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (colors)
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)

private
  complete : (m : ℕ) (P : Type₀) → Full (colors m P) m
  complete zero P = empty-full
  complete (suc m) P = add-full (complete m P)

  repeated-connected : (m q : ℕ) (P : Type₀) → isConnected q P
    → isConnected (m · q) (iterated (colors m P))
  repeated-connected zero q P c = isConnectedZero ⊥
  repeated-connected (suc m) q P c =
    subst (λ j → isConnected j (iterated (colors (suc m) P))) (+-comm (m · q) q)
      (connected-join (m · q) q (repeated-connected m q P c) c)

module At (B : Type₀) (b₀ : B) (q : ℕ) (connected : isConnected (suc q) B) (m : ℕ) where
  stages : B → ℕ → Type₀
  stages b = Stage (skeleton (colors m (b₀ ≡ b)))

  Total : ℕ → Type₀
  Total s = Σ B (λ b → stages b s)

  include : (s : ℕ) → Total s → Total (suc s)
  include s (b , z) = b , step (skeleton (colors m (b₀ ≡ b))) s z

  projection : Total m → B
  projection = fst

  projection-connected : isConnectedFun (m · q) projection
  projection-connected b = isConnectedRetractFromIso (m · q)
    (compIso (invIso (fiberProjIso B (λ y → stages y m) b))
      (full-iso (colors m (b₀ ≡ b)) m (complete m (b₀ ≡ b))))
    (repeated-connected m q (b₀ ≡ b) (isConnectedPath q connected b₀ b))

  module Cohomology {ℓ : Level} (G : AbGroup ℓ) (d : ℕ) (range : 2 + d ≤ m · q) where
    private
      maps = elim.isIsoPrecompose projection (2 + d) (λ _ → EM G d , hLevelEM G d)
        (isConnectedFun≤ (2 + d) (m · q) projection range projection-connected)

    equivalence : AbGroupEquiv (coHomGr d G B) (coHomGr d G (Total m))
    equivalence .fst = isoToEquiv (ST.setTruncIso maps)
    equivalence .snd = coHomHom d projection .snd

    computes : equivalence .fst .fst ≡ coHomFun {G = G} d projection
    computes = refl

module EMBase (n m : ℕ) where
  module Join = At (EM ℤ/2 (suc n)) (0ₖ (suc n)) (suc n) (isConnectedEM {G' = ℤ/2} (suc n)) m
  in-window : (D : ℕ) → 2 + D ≤ m · suc n → (d : ℕ) → d ≤ D
    → AbGroupEquiv (coHomGr d ℤ/2 (EM ℤ/2 (suc n))) (coHomGr d ℤ/2 (Join.Total m))
  in-window D bound d d≤D = Join.Cohomology.equivalence ℤ/2 d
    (≤-trans (suc-≤-suc (suc-≤-suc d≤D)) bound)

module Degree32 where
  module K16 = EMBase 15 3
  three-colors : (d : ℕ) → d ≤ 32 →
    AbGroupEquiv (coHomGr d ℤ/2 (EM ℤ/2 16)) (coHomGr d ℤ/2 (K16.Join.Total 3))
  three-colors = K16.in-window 32 (14 , refl)
