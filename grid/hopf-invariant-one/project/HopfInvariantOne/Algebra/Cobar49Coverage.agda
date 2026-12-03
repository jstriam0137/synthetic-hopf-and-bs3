{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Coverage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _∸_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (Σ; _,_)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Algebra.CommRing
open import HopfInvariantOne.Algebra.Cobar49Check using (Position; left; middle; right)
open import HopfInvariantOne.Algebra.Cobar49Enumeration using (RelevantColumn; pure; mixed)
open import HopfInvariantOne.Algebra.MilnorProjection using
  (MilnorMonomial; monomial; Mixed; contains-y; contains-higher; twoPower)
import HopfInvariantOne.Algebra.MilnorProjection as MP

higherDegree : List ℕ → ℕ
higherDegree [] = 0
higherDegree (h ∷ hs) = (twoPower (suc (suc (suc h))) ∸ 1) + higherDegree hs

degree : MilnorMonomial → ℕ
degree (monomial a b hs) = a + 3 · b + higherDegree hs

degree-xy : (a b : ℕ) → degree (monomial a b []) ≡ a + 3 · b
degree-xy a b = Nat.+-zero (a + 3 · b)

degree-pure : (a : ℕ) → degree (monomial a 0 []) ≡ a
degree-pure a = degree-xy a 0 ∙ Nat.+-zero a

transport-total : {a b c a' b' c' : ℕ}
  → a ≡ a' → b ≡ b' → c ≡ c' → a + b + c ≡ 49 → a' + b' + c' ≡ 49
transport-total pa pb pc total = sym (λ i → pa i + pb i + pc i) ∙ total

record Degree49Column : Type₀ where
  constructor degree49column
  field
    firstMonomial secondMonomial thirdMonomial : MilnorMonomial
    first-positive : 0 < degree firstMonomial
    second-positive : 0 < degree secondMonomial
    third-positive : 0 < degree thirdMonomial
    total-degree : degree firstMonomial + degree secondMonomial + degree thirdMonomial ≡ 49

module InRing {ℓ} (R : CommRing ℓ) where
  module M = MP.InRing R
  private Carrier = fst R

  relevantFormula : Carrier → Carrier → Carrier → Carrier → RelevantColumn → Carrier
  relevantFormula X₁ X₂ X₃ X₄ (pure a b c total) =
    M.pureColumnFormula X₁ X₂ X₃ X₄ (suc a) (suc b) (suc c)
  relevantFormula X₁ X₂ X₃ X₄ (mixed left a b c d total) =
    M.mixedLeftFormula X₁ X₂ X₃ X₄ a b (suc c) (suc d)
  relevantFormula X₁ X₂ X₃ X₄ (mixed middle a b c d total) =
    M.mixedMiddleFormula X₁ X₂ X₃ X₄ a b (suc c) (suc d)
  relevantFormula X₁ X₂ X₃ X₄ (mixed right a b c d total) =
    M.mixedRightFormula X₁ X₂ X₃ X₄ a b (suc c) (suc d)

  Covered : Carrier → Carrier → Carrier → Carrier
    → MilnorMonomial → MilnorMonomial → MilnorMonomial → Type ℓ
  Covered X₁ X₂ X₃ X₄ m n p =
    (M.columnProjection X₁ X₂ X₃ X₄ m n p ≡ CommRingStr.0r (snd R))
    ⊎ Σ RelevantColumn (λ c →
      M.columnProjection X₁ X₂ X₃ X₄ m n p ≡ relevantFormula X₁ X₂ X₃ X₄ c)

  pure-covered : (X₁ X₂ X₃ X₄ : Carrier) (a b c : ℕ)
    → 0 < a → 0 < b → 0 < c → a + b + c ≡ 49
    → Covered X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial b 0 []) (monomial c 0 [])
  pure-covered X₁ X₂ X₃ X₄ zero b c pa pb pc total = rec (¬-<-zero pa)
  pure-covered X₁ X₂ X₃ X₄ (suc a) zero c pa pb pc total = rec (¬-<-zero pb)
  pure-covered X₁ X₂ X₃ X₄ (suc a) (suc b) zero pa pb pc total = rec (¬-<-zero pc)
  pure-covered X₁ X₂ X₃ X₄ (suc a) (suc b) (suc c) pa pb pc total =
    inr (pure a b c total , M.pureColumn-formula X₁ X₂ X₃ X₄ (suc a) (suc b) (suc c))

  left-covered : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → 0 < c → 0 < d → a + 3 · suc b + c + d ≡ 49
    → Covered X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial d 0 [])
  left-covered X₁ X₂ X₃ X₄ a b zero d pc pd total = rec (¬-<-zero pc)
  left-covered X₁ X₂ X₃ X₄ a b (suc c) zero pc pd total = rec (¬-<-zero pd)
  left-covered X₁ X₂ X₃ X₄ a b (suc c) (suc d) pc pd total =
    inr (mixed left a b c d total , M.mixedLeft-formula X₁ X₂ X₃ X₄ a b (suc c) (suc d))

  middle-covered : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → 0 < c → 0 < d → a + 3 · suc b + c + d ≡ 49
    → Covered X₁ X₂ X₃ X₄ (monomial c 0 []) (monomial a (suc b) []) (monomial d 0 [])
  middle-covered X₁ X₂ X₃ X₄ a b zero d pc pd total = rec (¬-<-zero pc)
  middle-covered X₁ X₂ X₃ X₄ a b (suc c) zero pc pd total = rec (¬-<-zero pd)
  middle-covered X₁ X₂ X₃ X₄ a b (suc c) (suc d) pc pd total =
    inr (mixed middle a b c d total , M.mixedMiddle-formula X₁ X₂ X₃ X₄ a b (suc c) (suc d))

  right-covered : (X₁ X₂ X₃ X₄ : Carrier) (a b c d : ℕ)
    → 0 < c → 0 < d → a + 3 · suc b + c + d ≡ 49
    → Covered X₁ X₂ X₃ X₄ (monomial c 0 []) (monomial d 0 []) (monomial a (suc b) [])
  right-covered X₁ X₂ X₃ X₄ a b zero d pc pd total = rec (¬-<-zero pc)
  right-covered X₁ X₂ X₃ X₄ a b (suc c) zero pc pd total = rec (¬-<-zero pd)
  right-covered X₁ X₂ X₃ X₄ a b (suc c) (suc d) pc pd total =
    inr (mixed right a b c d total , M.mixedRight-formula X₁ X₂ X₃ X₄ a b (suc c) (suc d))

  -- Complete coverage of arbitrary positive Milnor monomial triples of
  -- internal degree 49. No finite-enumeration membership is an input.
  degree49-column-coverage : (X₁ X₂ X₃ X₄ : Carrier) (m n p : MilnorMonomial)
    → 0 < degree m → 0 < degree n → 0 < degree p
    → degree m + degree n + degree p ≡ 49
    → Covered X₁ X₂ X₃ X₄ m n p
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a b (h ∷ hs)) n p pm pn pp total =
    inl (M.higher-in-first X₁ X₂ X₃ X₄ a b h hs n p)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d (h ∷ hs)) p pm pn pp total =
    inl (M.higher-in-second X₁ X₂ X₃ X₄ (monomial a b []) c d h hs p)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d []) (monomial e f (h ∷ hs)) pm pn pp total =
    inl (M.higher-in-third X₁ X₂ X₃ X₄ (monomial a b []) (monomial c d []) e f h hs)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e 0 []) pm pn pp total =
    pure-covered X₁ X₂ X₃ X₄ a c e
      (subst (0 <_) (degree-pure a) pm)
      (subst (0 <_) (degree-pure c) pn)
      (subst (0 <_) (degree-pure e) pp)
      (transport-total (degree-pure a) (degree-pure c) (degree-pure e) total)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e 0 []) pm pn pp total =
    left-covered X₁ X₂ X₃ X₄ a b c e
      (subst (0 <_) (degree-pure c) pn)
      (subst (0 <_) (degree-pure e) pp)
      (transport-total (degree-xy a (suc b)) (degree-pure c) (degree-pure e) total)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e 0 []) pm pn pp total =
    middle-covered X₁ X₂ X₃ X₄ c d a e
      (subst (0 <_) (degree-pure a) pm)
      (subst (0 <_) (degree-pure e) pp)
      (cong (_+ e) (Nat.+-comm (c + 3 · suc d) a)
       ∙ transport-total (degree-pure a) (degree-xy c (suc d)) (degree-pure e) total)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c 0 []) (monomial e (suc f) []) pm pn pp total =
    right-covered X₁ X₂ X₃ X₄ e f a c
      (subst (0 <_) (degree-pure a) pm)
      (subst (0 <_) (degree-pure c) pn)
      (sym (Nat.+-assoc (e + 3 · suc f) a c)
       ∙ Nat.+-comm (e + 3 · suc f) (a + c)
       ∙ transport-total (degree-pure a) (degree-pure c) (degree-xy e (suc f)) total)
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c (suc d) []) (monomial e f []) pm pn pp total =
    inl (M.two-mixed₁₂ X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c (suc d) []) (monomial e f [])
      (contains-y a b []) (contains-y c d []))
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e (suc f) []) pm pn pp total =
    inl (M.two-mixed₁₃ X₁ X₂ X₃ X₄ (monomial a (suc b) []) (monomial c 0 []) (monomial e (suc f) [])
      (contains-y a b []) (contains-y e f []))
  degree49-column-coverage X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e (suc f) []) pm pn pp total =
    inl (M.two-mixed₂₃ X₁ X₂ X₃ X₄ (monomial a 0 []) (monomial c (suc d) []) (monomial e (suc f) [])
      (contains-y c d []) (contains-y e f []))

  column49-elim : ∀ {ℓ'} (X₁ X₂ X₃ X₄ : Carrier) (Property : Carrier → Type ℓ')
    → Property (CommRingStr.0r (snd R))
    → ((c : RelevantColumn) → Property (relevantFormula X₁ X₂ X₃ X₄ c))
    → (m n p : MilnorMonomial)
    → 0 < degree m → 0 < degree n → 0 < degree p
    → degree m + degree n + degree p ≡ 49
    → Property (M.columnProjection X₁ X₂ X₃ X₄ m n p)
  column49-elim X₁ X₂ X₃ X₄ Property atZero atRelevant m n p pm pn pp total
    with degree49-column-coverage X₁ X₂ X₃ X₄ m n p pm pn pp total
  ... | inl equation = subst Property (sym equation) atZero
  ... | inr (c , equation) = subst Property (sym equation) (atRelevant c)
