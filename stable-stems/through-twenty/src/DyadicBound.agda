{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DyadicBound where

-- A collision among the 2^(r+1) binary multiples of x drops
-- the exponent by one step. The group may lack decidable equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤SumLeft; ≤-+ʳ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin⊎Fin-Fin+; isPropFin1; pigeonhole)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Bound)
open import DyadicPowers using (size; module At)
open IsGroupHom

private
  positive : (r : ℕ) → 1 ≤ size r
  positive zero = ≤-refl
  positive (suc r) = ≤-trans (positive r) ≤SumLeft

  halves : (r : ℕ) → Iso (Fin (size r) ⊎ Fin (size r)) (Fin (size (suc r)))
  halves r = Iso-Fin⊎Fin-Fin+

module For (V : AbGroup ℓ-zero) where
  open At V
  private
    module A = AbGroupStr (snd V)

    digit : (x : fst V) {r : ℕ} (f : Fin r → fst V) → Fin r ⊎ Fin r → fst V
    digit x f (inl i) = f i
    digit x f (inr i) = x A.+ f i

    word : (r : ℕ) (x : fst V) → Fin (size r) → fst V
    word zero x i = A.0g
    word (suc r) x i = digit x (word r (D 1 x)) (Iso.inv (halves r) i)

    killed : (k r : ℕ) (x : fst V) → D k x ≡ A.0g → (i : Fin (size r)) → D k (word r x i) ≡ A.0g
    killed k zero x z i = pres1 (snd (mul k))
    killed k (suc r) x z i with Iso.inv (halves r) i
    ... | inl t = killed k r (D 1 x) (step k x ∙ cong (D 1) z ∙ pres1 (snd (mul 1))) t
    ... | inr t = pres· (snd (mul k)) _ _
      ∙ cong₂ A._+_ z (killed k r (D 1 x) (step k x ∙ cong (D 1) z ∙ pres1 (snd (mul 1))) t)
      ∙ A.+IdL _

    collision : (r : ℕ) (x : fst V) → D (suc r) x ≡ A.0g →
      (i j : Fin (size (suc r))) → ¬ (i ≡ j) → word (suc r) x i ≡ word (suc r) x j → D r x ≡ A.0g
    branch : (k : ℕ) (x : fst V) → D (suc k) x ≡ A.0g → (u v : Fin (size k)) → ¬ (u ≡ v) →
      word k (D 1 x) u ≡ word k (D 1 x) v → D k x ≡ A.0g
    branch zero x z u v ne _ = ⊥.rec (ne (isPropFin1 u v))
    branch (suc k) x z u v ne q = sym (step k x) ∙ collision k (D 1 x)
      (step (suc k) x ∙ z) u v ne q

    collision r x z i j diff e = compare (Iso.inv splitIso i) (Iso.inv splitIso j)
      (λ p → diff (sym (Iso.sec splitIso i) ∙ cong (Iso.fun splitIso) p ∙ Iso.sec splitIso j)) e
      where
      splitIso = halves r
      f = word r (D 1 x)

      zero-tail = killed r r (D 1 x) (step r x ∙ z)
      across : (u v : Fin (size r)) → x A.+ f u ≡ f v → D r x ≡ A.0g
      across u v p = sym (A.+IdR _) ∙ cong (D r x A.+_) (sym (zero-tail u))
        ∙ sym (pres· (snd (mul r)) x (f u)) ∙ cong (D r) p ∙ zero-tail v

      compare : (u v : Fin (size r) ⊎ Fin (size r)) → ¬ (u ≡ v) →
        digit x f u ≡ digit x f v → D r x ≡ A.0g
      compare (inl u) (inl v) ne p = branch r x z u v (λ q → ne (cong inl q)) p
      compare (inr u) (inr v) ne p = branch r x z u v (λ q → ne (cong inr q))
        (GroupTheory.·CancelL (AbGroup→Group V) x p)
      compare (inl u) (inr v) ne p = across v u (sym p)
      compare (inr u) (inl v) ne p = across u v p

  drop : (r : ℕ) → Bound (size r) (fst V) → (x : fst V) →
    D (suc r) x ≡ A.0g → D r x ≡ A.0g
  drop r b x z = T.rec (A.is-set _ _) (λ { (label , force) →
    let i , j , diff , p = pigeonhole (≤-+ʳ {k = size r} (positive r)) label in
    collision r x z i j diff (force i j p) }) (b (size (suc r)) (word (suc r) x))
