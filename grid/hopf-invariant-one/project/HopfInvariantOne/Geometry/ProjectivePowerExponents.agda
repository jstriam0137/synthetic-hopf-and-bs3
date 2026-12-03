{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectivePowerExponents where

-- The indices of the iterated projective Künneth chart enumerate
-- exactly the exponent vectors with the prescribed total degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; ∸+; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ΣPathP)
import Cubical.Data.FinData.Properties as F
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Degrees
import HopfInvariantOne.Geometry.ProjectivePowerCoordinates as P
module D = Degrees.At using (Labels; p; q; degree; at; located)

Exponents : ℕ → Type₀
Exponents zero = ℕ
Exponents (suc r) = Exponents r × ℕ
weight : (r : ℕ) → Exponents r → ℕ
weight zero e = e
weight (suc r) (v , e) = weight r v + e
axes : (r d : ℕ) → P.Index r d → Exponents r
axes zero d _ = d
axes (suc r) d (j , i) = axes r (D.p d j) i , D.q d j
private
  degree+ : ∀ d j → D.p d j + D.q d j ≡ d
  degree+ d j = sym (PlusBis.+'≡+ (D.p d j) (D.q d j)) ∙ D.degree d j
graded : ∀ r d i → weight r (axes r d i) ≡ d
graded zero d i = refl
graded (suc r) d (j , i) = cong (_+ D.q d j) (graded r (D.p d j) i) ∙ degree+ d j

label : ∀ r d (v : Exponents r) → weight r v ≡ d → P.Index r d
label zero d v e = tt
label (suc r) d (v , x) e = j , label r (D.p d j) v (sym at-weight)
  where
  bound : weight r v ≤ d
  bound = subst (weight r v ≤_) e ≤SumLeft
  j = D.at d (weight r v) bound
  at-weight = D.located d (weight r v) bound

reads : ∀ r d v e → axes r d (label r d v e) ≡ v
reads zero d v e = sym e
reads (suc r) d (v , x) e = cong₂ _,_ (reads r (D.p d j) v (sym at-weight))
  (cong₂ _∸_ (sym e) at-weight ∙ ∸+ x (weight r v))
  where
  bound = subst (weight r v ≤_) e ≤SumLeft
  j = D.at d (weight r v) bound
  at-weight = D.located d (weight r v) bound

private
  move : (r d : ℕ) (j k : D.Labels d) (w : j ≡ k) (i : P.Index r (D.p d j)) →
    axes r (D.p d k) (subst (λ a → P.Index r (D.p d a)) w i) ≡ axes r (D.p d j) i
  move r d j k w = J (λ k w → (i : P.Index r (D.p d j)) →
    axes r (D.p d k) (subst (λ a → P.Index r (D.p d a)) w i) ≡ axes r (D.p d j) i)
    (λ i → cong (axes r (D.p d j)) (transportRefl i)) w

injective : ∀ r d i j → axes r d i ≡ axes r d j → i ≡ j
injective zero d i j p = refl
injective (suc r) d (j , a) (k , b) p = ΣPathP (h , toPathP
  (injective r (D.p d k) _ b (move r d j k h a ∙ cong fst p)))
  where
  h : j ≡ k
  h = F.inj-toℕ (sym (graded r (D.p d j) a) ∙ cong (weight r) (cong fst p) ∙ graded r (D.p d k) b)

enumeration : (r d : ℕ) → Iso (P.Index r d) (Σ[ v ∈ Exponents r ] weight r v ≡ d)
Iso.fun (enumeration r d) i = axes r d i , graded r d i
Iso.inv (enumeration r d) (v , e) = label r d v e
Iso.ret (enumeration r d) i = injective r d _ i (reads r d (axes r d i) (graded r d i))
Iso.sec (enumeration r d) (v , e) = Σ≡Prop (λ _ → isSetℕ _ _) (reads r d v e)
