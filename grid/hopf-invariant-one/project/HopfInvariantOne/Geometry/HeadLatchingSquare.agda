{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.HeadLatchingSquare where
-- Restrict an actual normalized pushout map to its initial two arms.
-- The resulting map factors up to the prescribed homotopy through the
-- left target vertex. The equality on the glued intersection is explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split

turn : ∀ {ℓ} {X : Type ℓ} {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : d ≡ c) →
  Square (p ∙∙ q ∙∙ sym r) p refl (r ∙ sym q)
turn p q r = compPath→Square (sym (lUnit p) ∙ sym initial)
  where
  k = q ∙ sym r
  initial : (p ∙∙ q ∙∙ sym r) ∙ (r ∙ sym q) ≡ p
  initial = cong₂ _∙_ (doubleCompPath≡compPath p q (sym r)) (sym (symDistr q (sym r)))
    ∙ sym (assoc p k (sym k)) ∙ cong (p ∙_) (rCancel k) ∙ sym (rUnit p)

module At {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (f' : A' →∙ B') (g' : A' →∙ C') (a : A →∙ A')
  (b : B →∙ B') (c : C →∙ C') (t : A' →∙ C)
  (ls : b ∘∙ f ≡ f' ∘∙ a) (fac : c ∘∙ t ≡ g') where
  module U = Split.Construction f f' g' a b c t ls fac
  module M = U.M
  module R = M.R
  L : Pointed ℓ
  L = Pushout (f .fst) (a .fst) , inl (pt B)
  join : L →∙ M.M.S.P
  join .fst (inl x) = inl x
  join .fst (inr y) = inr (t .fst y)
  join .fst (push x i) = push x i
  join .snd = refl

  attachment : L →∙ B'
  attachment .fst (inl x) = b .fst x
  attachment .fst (inr y) = f' .fst y
  attachment .fst (push x i) = ls i .fst x
  attachment .snd = b .snd

  private
    left : typ B' → typ M.T.P
    left = inl
    right : typ C' → typ M.T.P
    right = inr
    side : (y : typ A') → right (c .fst (t .fst y)) ≡ left (f' .fst y)
    side y = (λ i → right (fac i .fst y)) ∙ sym (push y)
    cell : (x : typ A) → PathP (λ j → left (b .fst (f .fst x)) ≡ side (a .fst x) j)
      (cong R.map (push x)) (cong left (λ i → ls i .fst x))
    cell x = subst (λ e → Square e (cong left (λ i → ls i .fst x)) refl (side (a .fst x)))
      (sym change) (turn _ (push (a .fst x)) (cong right (λ i → fac i .fst (a .fst x))))
      where
      change = cong (λ d → cong left (λ i → ls i .fst x) ∙∙ push (a .fst x) ∙∙ cong right (sym d))
        (U.right-square-point x)
  raw : (z : typ L) → R.map (join .fst z) ≡ left (attachment .fst z)
  raw (inl x) = refl
  raw (inr y) = side y
  raw (push x i) j = cell x j i

  completed : (z : typ L) → M.M.map .fst (join .fst z) ≡ inl (attachment .fst z)
  completed z = funExt⁻ M.underlying-map (join .fst z) ∙ raw z
