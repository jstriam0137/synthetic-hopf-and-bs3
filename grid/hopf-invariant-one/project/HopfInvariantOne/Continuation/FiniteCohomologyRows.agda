{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.FiniteCohomologyRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; zero-≤; ≤-refl; pred-≤-pred; suc-≤-suc; ¬-<-zero)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.FinSet using (isFinSet; isFinOrd; isFinOrdUnit)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma
import Cubical.Data.SumFin as N
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv; compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Connected using (H⁰conn; G→H⁰→G)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Serre.FiniteCoefficientTensor using (cohomology-double-zero)
import HopfInvariantOne.Continuation.BinaryCoordinateFunctions as F
import HopfInvariantOne.Continuation.FiniteBinaryCoordinates as B

private
  bounded : (P : ℕ → Type₀) (n : ℕ) → ((i : ℕ) → i ≤ n → PT.∥ P i ∥₁)
    → PT.∥ ((i : ℕ) → i ≤ n → P i) ∥₁
  bounded P zero each = PT.map (λ x → λ { zero b → x ; (suc i) b → Empty.rec (¬-<-zero b) }) (each zero ≤-refl)
  bounded P (suc n) each = PT.map2 (λ x xs → λ { zero b → x ; (suc i) b → xs i (pred-≤-pred b) })
    (each zero zero-≤) (bounded (λ i → P (suc i)) n (λ i b → each (suc i) (suc-≤-suc b)))
  repeat : AbGroupEquiv Scalars (ΠAbGroup {X = Unit} (λ _ → Scalars))
  repeat .fst = isoToEquiv (iso (λ b _ → b) (λ f → f tt) (λ f → funExt λ { tt → refl }) (λ _ → refl))
  repeat .snd = makeIsGroupHom λ _ _ → refl

module At (X : Pointed₀) (D : ℕ) (conn : isConnected 2 (typ X))
  (finite : (i : ℕ) → i ≤ D → isFinSet (coHom i ℤ/2 (typ X))) where

  Y = typ X
  Charts = (i : ℕ) → i ≤ D → Σ[ n ∈ ℕ ] AbGroupEquiv (coHomGr i ℤ/2 Y) (F.Row n)
  charts : PT.∥ Charts ∥₁
  charts = bounded (λ i → Σ[ n ∈ ℕ ] AbGroupEquiv (coHomGr i ℤ/2 Y) (F.Row n)) D λ i b →
    PT.map (λ { (n , e) → n , compGroupEquiv (invGroupEquiv e) (F.chart n) })
      (B.At.basis (coHomGr i ℤ/2 Y) (finite i b) (cohomology-double-zero Y i))

  module Chosen (rows : Charts) where
    private
      bounded-chart : (i : ℕ) → Dec (i ≤ D) → Σ[ n ∈ ℕ ] (i ≤ D → AbGroupEquiv (coHomGr i ℤ/2 Y) (F.Row n))
      bounded-chart i (yes b) = rows i b .fst , λ _ → rows i b .snd
      bounded-chart i (no  nb) = 0 , λ b → Empty.rec (nb b)
      row : (i : ℕ) → Σ[ n ∈ ℕ ] (i ≤ D → AbGroupEquiv (coHomGr i ℤ/2 Y) (F.Row n))
      row i = bounded-chart i (≤Dec i D)
    Label : ℕ → Type₀
    Label zero = Unit
    Label (suc t) = N.Fin (row (suc t) .fst)
    orders : (t : ℕ) → isFinOrd (Label t)
    orders zero = isFinOrdUnit
    orders (suc t) = row (suc t) .fst , idEquiv _
    chart : (i : ℕ) → i ≤ D → AbGroupEquiv (coHomGr i ℤ/2 Y) (ΠAbGroup {X = Label i} (λ _ → Scalars))
    chart zero _ = compGroupEquiv (H⁰conn conn ℤ/2) (compGroupEquiv binary repeat)
    chart (suc i) = row (suc i) .snd
    private
      bit : ∀ {A : Type₀} {i j : A} → Dec (i ≡ j) → Bool
      bit (yes _) = true
      bit (no _) = false
      one : ∀ {A : Type₀} {i : A} (q : Dec (i ≡ i)) → bit q ≡ true
      one (yes _) = refl
      one (no e) = Empty.rec (e refl)
      off : ∀ {A : Type₀} {i j : A} (q : Dec (i ≡ j)) → ¬ (i ≡ j) → bit q ≡ false
      off (no _) ne = refl
      off (yes p) ne = Empty.rec (ne p)
      delta : ∀ {n} → N.Fin n → N.Fin n → Bool
      delta {n} i j = bit {A = N.Fin n} {i} {j} (N.discreteFin i j)
    named : (t : ℕ) → t ≤ D → Label t → coHom t ℤ/2 Y
    named zero b tt = ST.∣ (λ _ → fone) ∣₂
    named (suc t) b i = invEq (chart (suc t) b .fst) (delta i)
    diagonal : ∀ t (b : t ≤ D) (i : Label t) → chart t b .fst .fst (named t b i) i ≡ true
    diagonal zero b tt = cong (binary .fst .fst) (G→H⁰→G conn ℤ/2 fone)
    diagonal (suc t) b i = cong (λ z → z i) (secEq (chart (suc t) b .fst) (delta i))
      ∙ one (N.discreteFin i i)
    elsewhere : ∀ t (b : t ≤ D) (i j : Label t) → ¬ (i ≡ j) → chart t b .fst .fst (named t b i) j ≡ false
    elsewhere zero b tt tt ne = Empty.rec (ne refl)
    elsewhere (suc t) b i j ne = cong (λ z → z j) (secEq (chart (suc t) b .fst) (delta i))
      ∙ off (N.discreteFin i j) ne
