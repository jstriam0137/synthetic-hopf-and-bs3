{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.ExpressionParity where

-- Collect the Steenrod words multiplying each of the four first-layer
-- generators. The test below checks identities one generator at a time.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _≡ᵇ_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_; map; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import StemSeven.HighObservationExpressions as W

open W using (module E)
private
  a b c d : Fin 4
  a = 0 , tt
  b = 1 , tt
  c = 2 , tt
  d = 3 , tt

  coeff : Bool → List Word
  coeff true = [] ∷ []
  coeff false = []

column : Fin 4 → {n : ℕ} → E.Term n → List Word
column i E.zero-term = []
column i (E.generator j) = coeff (fst i ≡ᵇ fst j)
column i (E.sum s t) = column i s ++ column i t
column i (E.square k s) = map (k ∷_) (column i s)

Clear : {n : ℕ} → E.Term n → Type₀
Clear t = (Check.normal-parity 6 (column a t) ≡ [])
        × (Check.normal-parity 6 (column b t) ≡ [])
        × (Check.normal-parity 6 (column c t) ≡ [])
        × (Check.normal-parity 6 (column d t) ≡ [])

module At {ℓ} (G : AbGroup ℓ) (act : SquareAction G)
  (twice : (x : fst G) → AbGroupStr._+_ (snd G) x x ≡ AbGroupStr.0g (snd G)) where
  private
    open AbGroupStr (snd G) using (_+_; 0g; +IdL; +IdR; +Assoc; +Comm)
    open SquareAction act using (Sq)
    open IsGroupHom
    A = Fin 4 → fst G

  eval : A → {n : ℕ} → E.Term n → fst G
  eval g E.zero-term = 0g
  eval g (E.generator j) = g j
  eval g (E.square k s) = fst (Sq k) (eval g s)
  eval g (E.sum s t) = eval g s + eval g t

  private
    module Single (x : fst G) where
      module C = Check.At.With G act twice x
      open C using (value; read)

      append : (u v : List Word) → read (u ++ v) ≡ read u + read v
      append [] v = sym (+IdL _)
      append (w ∷ ws) v = cong (value w +_) (append ws v) ∙ +Assoc _ _ _

      square : (k : ℕ) (u : List Word) → read (map (k ∷_) u) ≡ fst (Sq k) (read u)
      square k [] = sym (pres1 (snd (Sq k)))
      square k (w ∷ ws) = cong (fst (Sq k) (value w) +_) (square k ws)
        ∙ sym (pres· (snd (Sq k)) _ _)

      scale : Bool → fst G
      scale true = x
      scale false = 0g

      entry : (z : Bool) → read (coeff z) ≡ scale z
      entry true = +IdR x
      entry false = refl

      delta : Fin 4 → A
      delta i j = scale (fst i ≡ᵇ fst j)

      agree : (i : Fin 4) {n : ℕ} (t : E.Term n) → read (column i t) ≡ eval (delta i) t
      agree i E.zero-term = refl
      agree i (E.generator j) = entry (fst i ≡ᵇ fst j)
      agree i (E.square k s) = square k (column i s) ∙ cong (fst (Sq k)) (agree i s)
      agree i (E.sum s t) = append (column i s) (column i t) ∙ cong₂ _+_ (agree i s) (agree i t)

      zero : (i : Fin 4) {n : ℕ} (t : E.Term n) → Check.normal-parity 6 (column i t) ≡ []
        → eval (delta i) t ≡ 0g
      zero i t p = sym (agree i t) ∙ C.cancels 6 (column i t) p

    _⊕_ : A → A → A
    (g ⊕ h) i = g i + h i

    exchange : (x y z w : fst G) → (x + y) + (z + w) ≡ (x + z) + (y + w)
    exchange x y z w = sym (+Assoc x y (z + w))
      ∙ cong (x +_) (+Assoc y z w ∙ cong (_+ w) (+Comm y z) ∙ sym (+Assoc z y w))
      ∙ +Assoc x z (y + w)

    linear : (g h : A) {n : ℕ} (t : E.Term n) → eval (g ⊕ h) t ≡ eval g t + eval h t
    linear g h E.zero-term = sym (+IdL _)
    linear g h (E.generator j) = refl
    linear g h (E.square k s) = cong (fst (Sq k)) (linear g h s) ∙ pres· (snd (Sq k)) _ _
    linear g h (E.sum s t) = cong₂ _+_ (linear g h s) (linear g h t) ∙ exchange _ _ _ _

    split : (g : A) → (Single.delta (g a) a ⊕ Single.delta (g b) b)
        ⊕ (Single.delta (g c) c ⊕ Single.delta (g d) d) ≡ g
    split g = funExt λ where
      (0 , tt) → cong₂ _+_ (+IdR (g a)) (+IdL 0g) ∙ +IdR _
      (1 , tt) → cong₂ _+_ (+IdL (g b)) (+IdL 0g) ∙ +IdR _
      (2 , tt) → cong₂ _+_ (+IdL 0g) (+IdR (g c)) ∙ +IdL _
      (3 , tt) → cong₂ _+_ (+IdL 0g) (+IdL (g d)) ∙ +IdL _

  abstract
    cancels : (g : A) {n : ℕ} (t : E.Term n) → Clear t → eval g t ≡ 0g
    cancels g t (pa , pb , pc , pd) = cong (λ h → eval h t) (sym (split g))
      ∙ combine (α ⊕ β) (γ ⊕ δ)
        (combine α β (Single.zero (g a) a t pa) (Single.zero (g b) b t pb))
        (combine γ δ (Single.zero (g c) c t pc) (Single.zero (g d) d t pd))
      where
      α β γ δ : A
      α = Single.delta (g a) a
      β = Single.delta (g b) b
      γ = Single.delta (g c) c
      δ = Single.delta (g d) d
      combine : (h k : A) → eval h t ≡ 0g → eval k t ≡ 0g → eval (h ⊕ k) t ≡ 0g
      combine h k p q = linear h k t ∙ cong₂ _+_ p q ∙ +IdL 0g

    equal : (g : A) {n : ℕ} (s t : E.Term n) → Clear (E.sum s t) → eval g s ≡ eval g t
    equal g s t p = sym (+IdR _) ∙ cong (eval g s +_) (sym (twice _))
      ∙ +Assoc _ _ _ ∙ cong (_+ eval g t) (cancels g (E.sum s t) p) ∙ +IdL _
