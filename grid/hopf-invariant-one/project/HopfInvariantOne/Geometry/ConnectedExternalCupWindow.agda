{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ConnectedExternalCupWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-comm; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; ≤-+ˡ)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinData.FinSet using (Fin≃Finℕ)
import Cubical.Axiom.Choice as Choice
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import HopfInvariantOne.Geometry.FiniteEMConnectivity as Conn
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Cup
import HopfInvariantOne.Geometry.FiniteExternalCupBinaryBasis as Binary
import HopfInvariantOne.Geometry.FiniteExternalCupBasisRows as Rows
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as Hom
import HopfInvariantOne.Geometry.HighHomotopyCupComparison as High
import HopfInvariantOne.Geometry.ConnectedDomainPostcomposition as Post
open PlusBis

-- Only the rows with complementary Y-degree through width are needed.
-- The actual external-cup sum, on pointed maps from a connected X,
-- retains all of the cohomology in this range.
module At (Y : Type₀) (lo width n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → p i +' q i ≡ lo + suc width)
  (basis : (i : F.Fin n) → Y → EM ℤ/2 (q i))
  (minimum : (i : F.Fin n) → suc lo ≤ p i) where
  d = lo + suc width
  P = Cup.Product.P (λ i → EM∙ ℤ/2 (p i))
  module B = Binary.At Y d n p q degree basis
  module R = Rows.At Y ℤ/2Ring d n p q degree basis
  W = R.Cup.S.W
  Φ = R.Cup.Φ
  k : ℕ → ℕ
  k j = lo + suc j
  bound : (j : ℕ) → j ≤ width → k j ≤ d
  bound j h = ≤-+ˡ {k = lo} (suc-≤-suc h)
  RowsComplete = (j : ℕ) (h : j ≤ width) → isEquiv (B.In.synthesis (k j) (bound j h))

  private
    family : F.Fin n → Type₀
    family i = EM ℤ/2 (p i)
    choice : Choice.satAC ℓ-zero (2 + lo) (F.Fin n)
    choice = subst (Choice.satAC ℓ-zero (2 + lo)) (sym (ua (Fin≃Finℕ {n = n}))) (Choice.FinSatAC (2 + lo) n)
    connected : isConnected (2 + lo) (typ P)
    connected = isOfHLevelRespectEquiv 0 (invEquiv (_ , choice family)) (isContrΠ λ i →
      Conn.connected-type-≤ (2 + lo) (suc (p i)) (suc-≤-suc (minimum i)) (isConnectedEM {G' = ℤ/2} (p i)))
    level : lo + (3 + width) ≡ 2 + d
    level = +-suc lo (2 + width) ∙ cong suc (+-suc lo (suc width))
    enough : (i : F.Fin n) → q i + (2 + p i) ≡ 2 + d
    enough i = +-suc (q i) (suc (p i)) ∙ cong suc (+-suc (q i) (p i))
      ∙ cong (2 +_) (+-comm (q i) (p i) ∙ sym (+'≡+ (p i) (q i)) ∙ degree i)

  fibers : B.Normalized → RowsComplete → isOfHLevelFun (suc lo) (Φ .fst)
  fibers normal rows = High.criterion lo width Φ connected
    (subst (λ l → isOfHLevel l (typ P)) (sym level) (isOfHLevelΠ (2 + d) λ i →
      subst (λ l → isOfHLevel l (family i)) (enough i) (isOfHLevelPlus (q i) (hLevelEM ℤ/2 (p i)))))
    (subst (λ l → isOfHLevel l (typ W)) (sym level) (isOfHLevelΠ (2 + d) λ _ → hLevelEM ℤ/2 d))
    test
    where
    test : (j : ℕ) (h : j ≤ width) → isEquiv (Hom.action (k j) Φ)
    test j h = R.InDegree.detects (k j) I.h I.complement I.terms (I.entries normal) (rows j h)
      where module I = B.In (k j) (bound j h)

  comparison : (X : Pointed₀) → isConnected (2 + lo) (typ X)
    → B.Normalized → RowsComplete → isEquiv (λ (h : X →∙ P) → Φ ∘∙ h)
  comparison X conn normal rows = Post.At.comparison (suc lo) X P W Φ conn (fibers normal rows)
