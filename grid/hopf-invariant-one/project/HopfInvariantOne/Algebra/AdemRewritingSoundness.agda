{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemRewritingSoundness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.AdemRewriting
open import HopfInvariantOne.Algebra.BooleanReflection using (half)
import HopfInvariantOne.Algebra.PrimaryAdem as SqAlg

module Construction {ℓ} (G : AbGroup ℓ) (action : SqAlg.SquareAction G) where
  open AbGroupStr (G .snd) renaming (_+_ to _+G_)
  open SqAlg.SquareAction action
  open SqAlg.Additive G

  evaluate : Word → G .fst → G .fst
  evaluate [] x = x
  evaluate (a ∷ w) x = Sq a .fst (evaluate w x)

  linear-sum : {S : Type} → Combination S → (S → G .fst) → G .fst
  linear-sum zero-sum f = 0g
  linear-sum (single x) f = f x
  linear-sum (s ⊞ t) f = linear-sum s f +G linear-sum t f

  sum-cong : {S : Type} (s : Combination S) (f g : S → G .fst)
    → (∀ x → f x ≡ g x) → linear-sum s f ≡ linear-sum s g
  sum-cong s f g paths = cong (linear-sum s) (funExt paths)

  sum-bind : {S T : Type} (s : Combination S) (f : S → Combination T) (g : T → G .fst)
    → linear-sum (bind s f) g ≡ linear-sum s (λ x → linear-sum (f x) g)
  sum-bind zero-sum f g = refl
  sum-bind (single x) f g = refl
  sum-bind (s ⊞ t) f g = cong₂ _+G_ (sum-bind s f g) (sum-bind t f g)

  sum-hom : {S : Type} (h : AbGroupHom G G) (s : Combination S) (f : S → G .fst)
    → h .fst (linear-sum s f) ≡ linear-sum s (λ x → h .fst (f x))
  sum-hom h zero-sum f = IsGroupHom.pres1 (h .snd)
  sum-hom h (single x) f = refl
  sum-hom h (s ⊞ t) f = IsGroupHom.pres· (h .snd) _ _
    ∙ cong₂ _+G_ (sum-hom h s f) (sum-hom h t f)

  sum-select : {S : Type} (b : Bool) (s : S) (f : S → G .fst)
    → linear-sum (select b s) f ≡ scale b (f s)
  sum-select false s f = refl
  sum-select true s f = refl

  sum-enumerate : {S : Type} (k : ℕ) (f : (j : ℕ) → j < k → Combination S)
    (v : S → G .fst) (t : ℕ → G .fst)
    → ((j : ℕ) (q : j < k) → linear-sum (f j q) v ≡ t j)
    → linear-sum (enumerate k f) v ≡ sumBelow k t
  sum-enumerate zero f v t paths = refl
  sum-enumerate (suc k) f v t paths = cong₂ _+G_ (paths k <-suc)
    (sum-enumerate k (λ j p → f j (≤-suc p)) v t (λ j p → paths j (≤-suc p)))

  rewrite-law : ∀ {w} (r : Redex w) x → evaluate w x
    ≡ linear-sum (summands r) (λ k → evaluate (next-word r k) x)
  rewrite-law (remove-zero w) x = Sq-zero (evaluate w x)
  rewrite-law (replace-pair a b w bad) x =
    adem a b (<→<ᵗ {n = a} {m = 2 · b} (subst (a <_) (double-sum b) bad)) (evaluate w x)
    ∙ sym (sum-enumerate (suc (half a))
          (λ j q → select (coefficient a b j) (j , q)) val
          (λ j → scale (coefficient a b j) (Sq ((a + b) ∸ j) .fst (Sq j .fst (evaluate w x))))
          (λ j q → sum-select (coefficient a b j) (j , q) val))
    where
    val : Branch (replace-pair a b w bad) → G .fst
    val (j , _) = Sq ((a + b) ∸ j) .fst (Sq j .fst (evaluate w x))
  rewrite-law (under a r) x = cong (Sq a .fst) (rewrite-law r x)
    ∙ sum-hom (Sq a) (summands r) (λ k → evaluate (next-word r k) x)

  reduction-sound : ∀ {w} (tree : Reduction w) d (same : degree w ≡ d) x
    → evaluate w x ≡ linear-sum (read-reduction tree d same) (λ t → evaluate (t .fst) x)
  reduction-sound (irreducible good) d same x = refl
  reduction-sound (reduce-at r children) d same x =
    rewrite-law r x
    ∙ sum-cong (summands r) (λ k → evaluate (next-word r k) x)
       (λ k → linear-sum (child-sum k) (λ t → evaluate (t .fst) x))
       (λ k → reduction-sound (children k) d (next-degree r k ∙ same) x)
    ∙ sym (sum-bind (summands r) child-sum (λ t → evaluate (t .fst) x))
    where
    child-sum = λ k → read-reduction (children k) d (next-degree r k ∙ same)

  spanning : ∀ w x → evaluate w x
    ≡ linear-sum (admissible-expansion w) (λ t → evaluate (t .fst) x)
  spanning w x = reduction-sound (reduce w) (degree w) refl x
