{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupBinaryBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; _∸_; discreteℕ; isSetℕ; +-comm; inj-m+; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; ≤-∸-+-cancel)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.Data.FinData.Base as F
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupBasisRows as Rows
import HopfInvariantOne.Geometry.ExternalCupAlignedEntry as E
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)
open PlusBis

module At (Y : Type₀) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → (p i +' q i) ≡ d)
  (basis : (i : F.Fin n) → Y → EM ℤ/2 (q i)) where
  module Row = Rows.At Y ℤ/2Ring d n p q degree basis using (Scalars; module Ch; module Cup; module T; complete)
  module Entry = E.At Y ℤ/2Ring
  module Cup = Row.Cup
  module Ch = Row.Ch
  Normalized = (i : F.Fin n) → Entry.C.Normal (q i) (basis i)
  module In (k : ℕ) (bound : k ≤ d) where
    h = d ∸ k
    complement : k +' h ≡ d
    complement = +'≡+ k h ∙ +-comm k h ∙ ≤-∸-+-cancel bound
    private
      matched : (i : F.Fin n) → k ≡ p i → q i ≡ h
      matched i a = inj-m+ {m = k} (sym (+'≡+ k (q i)) ∙ cong (λ t → t +' q i) a ∙ degree i ∙ sym complement ∙ +'≡+ k h)
      weighted : (i : F.Fin n) → k ≡ p i → ℤ/2 .fst → coHom h ℤ/2 Y
      weighted i a = ℤ/2-elim (0ₕ h) (subst (λ j → coHom j ℤ/2 Y) (matched i a) ST.∣ basis i ∣₂)
      term : (z : Row.Scalars k) (i : F.Fin n) → Dec (k ≡ p i) → coHom h ℤ/2 Y
      term z i (no _) = 0ₕ h
      term z i (yes a) = weighted i a (z (i , a))
      active : Normalized → (i : F.Fin n) (a : k ≡ p i) (s : ℤ/2 .fst) →
        H.action k (Cup.column i) (Entry.source k (p i) a s) ≡ Ch.at-degree k h d complement .fst (weighted i a s)
      active normal i a = ℤ/2-elim
        (cong (H.action k (Cup.column i)) (Entry.source-zero k (p i) a) ∙ cong ST.∣_∣₂ (lift-map k (Cup.column i) .snd)
          ∙ sym (Entry.target-zero k h d complement))
        (cong (λ c → H.action k c (Entry.source k (p i) a fone))
          (→∙Homogeneous≡ (Entry.C.homogeneous d) refl)
          ∙ Entry.reads-unit k (p i) (q i) h d a (matched i a) (degree i) complement (basis i) (normal i))
    terms : Row.Scalars k → F.Fin n → coHom h ℤ/2 Y
    terms z i = term z i (discreteℕ k (p i))
    when-missing : (z : Row.Scalars k) (i : F.Fin n) → (k ≡ p i → Empty.⊥) → terms z i ≡ 0ₕ h
    when-missing z i ne with discreteℕ k (p i)
    ... | no _ = refl
    ... | yes e = Empty.rec (ne e)
    when-present : (z : Row.Scalars k) (i : F.Fin n) (a : k ≡ p i) (e : q i ≡ h) →
      terms z i ≡ ℤ/2-elim (0ₕ h) (subst (λ j → coHom j ℤ/2 Y) e ST.∣ basis i ∣₂) (z (i , a))
    when-present z i a e with discreteℕ k (p i)
    ... | no ne = Empty.rec (ne a)
    ... | yes b = cong₂ (λ g c → ℤ/2-elim (0ₕ h) (subst (λ j → coHom j ℤ/2 Y) g ST.∣ basis i ∣₂) (z (i , c)))
      (isSetℕ _ _ (matched i b) e) (isSetℕ _ _ b a)
    entries : Normalized → (z : Row.Scalars k) (i : F.Fin n) → Row.T.coefficient k z i ≡ Ch.at-degree k h d complement .fst (terms z i)
    entries normal z i with discreteℕ k (p i)
    ... | no _ = sym (Entry.target-zero k h d complement)
    ... | yes a = active normal i a (z (i , a))
    synthesis : Row.Scalars k → coHom h ℤ/2 Y
    synthesis z = Ch.S.total-class h n (terms z)
  comparison : Normalized → ((k : ℕ) (bound : k ≤ d) → isEquiv (In.synthesis k bound)) → isEquiv (Cup.Φ .fst)
  comparison normal rank = Row.complete (λ k _ → d ∸ k) In.complement In.terms (λ k bound → In.entries k bound normal) rank
