{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteLexLeadingKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≟_; lt; eq; gt; <-trans)
open import Cubical.Data.Vec.Base using ([]; _∷_)
open import Cubical.Data.Bool using (Bool; true; false; _and_; dichotomyBool; false≢true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; Lex; smaller; later)
import HopfInvariantOne.Algebra.FiniteBlockParity as Fold

private
  Below : ∀ {n} → Heights n → Heights n → Type₀
  Below x y = (x ≡ y) ⊎ Lex x y
  trans : ∀ {n} {x y z : Heights n} → Lex x y → Lex y z → Lex x z
  trans (smaller h) (smaller k) = smaller (<-trans h k)
  trans (smaller h) (later k) = smaller h
  trans (later h) (smaller k) = smaller k
  trans (later h) (later k) = later (trans h k)
  grow : ∀ {n} {x y z : Heights n} → Below x y → Lex y z → Below x z
  grow (inl e) k = inr (subst (λ u → Lex u _) (sym e) k)
  grow (inr h) k = inr (trans h k)
  compare : ∀ {n} (x y : Heights n) → Below x y ⊎ Lex y x
  compare [] [] = inl (inl refl)
  compare (a ∷ x) (b ∷ y) with a ≟ b
  ... | lt p = inl (inr (smaller p))
  ... | gt p = inr (smaller p)
  ... | eq e with compare x y
  ...   | inl (inl p) = inl (inl (cong₂ _∷_ e p))
  ...   | inl (inr p) = inl (inr (subst (λ b → Lex (a ∷ x) (b ∷ y)) e (later p)))
  ...   | inr p = inr (subst (λ b → Lex (b ∷ y) (a ∷ x)) e (later p))

module At {A : Type₀} (order : isFinOrd A) {n : ℕ} (key : A → Heights n)
  (distinct : ∀ a b → key a ≡ key b → a ≡ b) where
  module S = Fold.At order using (parity; single; parity-add)
  private
    enum : F.Fin (order .fst) ≃ A
    enum = compEquiv FinData≃SumFin (invEquiv (order .snd))
  module Support (c : A → Bool) where
    private
      Best : ∀ l → (F.Fin l → A) → A → Type₀
      Best l list seed = Σ[ top ∈ A ] (c top ≡ true) × Below (key seed) (key top)
        × ((j : F.Fin l) → c (list j) ≡ true → Below (key (list j)) (key top))
      scan : ∀ l list seed → c seed ≡ true → Best l list seed
      scan zero list seed on = seed , on , inl refl , λ ()
      scan (suc l) list seed on with scan l (λ i → list (F.suc i)) seed on | dichotomyBool (c (list F.zero))
      ... | (top , yes , grows , bounds) | inr off = top , yes , grows , λ
        { F.zero h → E.rec (false≢true (sym off ∙ h)) ; (F.suc i) h → bounds i h }
      ... | (top , yes , grows , bounds) | inl head-on with compare (key (list F.zero)) (key top)
      ...   | inl small = top , yes , grows , λ { F.zero h → small ; (F.suc i) h → bounds i h }
      ...   | inr big = list F.zero , head-on , grow grows big , λ
        { F.zero h → inl refl ; (F.suc i) h → grow (bounds i h) big }
    maximum : (seed : A) → c seed ≡ true → Σ[ top ∈ A ] (c top ≡ true)
      × ((a : A) → c a ≡ true → (a ≡ top → E.⊥) → Lex (key a) (key top))
    maximum seed on = top , win .snd .fst , bound
      where
      win = scan (order .fst) (enum .fst) seed on
      top = win .fst
      bound : (a : A) → c a ≡ true → (a ≡ top → E.⊥) → Lex (key a) (key top)
      bound a h ne with subst (λ v → Below (key v) (key top)) (secEq enum a)
        (win .snd .snd .snd (invEq enum a) (cong c (secEq enum a) ∙ h))
      ... | inl e = E.rec (ne (distinct a top e))
      ... | inr less = less

  module Matrix (entry : A → A → Bool) (one : ∀ i → entry i i ≡ true)
    (above : ∀ i j → Lex (key j) (key i) → entry i j ≡ false) where
    row : (A → Bool) → A → Bool
    row c i = S.parity (λ j → c j and entry i j)
    detects : (c : A → Bool) (seed : A) → c seed ≡ true → Σ[ top ∈ A ] row c top ≡ true
    detects c seed on = top , S.single top _ off ∙ cong₂ _and_ (best .snd .fst) (one top)
      where
      best = Support.maximum c seed on
      top = best .fst
      off : ∀ j → (j ≡ top → E.⊥) → c j and entry top j ≡ false
      off j ne with dichotomyBool (c j)
      ... | inr p = cong (_and entry top j) p
      ... | inl p = cong₂ _and_ p (above top j (best .snd .snd j p ne))
    kernel : (c : A → Bool) → (∀ i → row c i ≡ false) → ∀ j → c j ≡ false
    kernel c h j with dichotomyBool (c j)
    ... | inr off = off
    ... | inl on = E.rec (false≢true (sym (h (w .fst)) ∙ w .snd))
      where w = detects c j on
