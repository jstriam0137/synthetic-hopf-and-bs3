{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarNamedSubcomplex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (canonical)
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comparison
import HopfInvariantOne.Algebra.ColoredCobarFiniteCone as Cone

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR)
  open Comparison.At A combine V twice m hiding (c-zero)
  c-zero : ∀ {n k} (x : Cell n k) → C.constant 0g x ≡ 0g
  c-zero no-colors = refl
  c-zero (skip x) = c-zero x
  c-zero (end x) = c-zero x
  c-zero (more x) = refl
  private
    c-add : ∀ {n k} v w (x : Cell n k) → C.constant v x + C.constant w x ≡ C.constant (v + w) x
    c-add v w no-colors = refl
    c-add v w (skip x) = c-add v w x
    c-add v w (end x) = c-add v w x
    c-add v w (more x) = +IdL 0g
    erase-constant : ∀ {n k} v (x : Cell n (suc k)) → B.erase (C.constant v) x ≡ C.constant v x
    erase-constant v (skip x) = erase-constant v x
    erase-constant v (end x) = refl
    erase-constant v (more x) = refl
    sum-constant : ∀ {n k} (f : A → V .fst) ys (x : Cell n k) → Q.sum (λ a → C.constant (f a) x) ys ≡ C.constant (Q.sum f ys) x
    sum-constant f [] x = sym (c-zero x)
    sum-constant f (a ∷ ys) x = cong (C.constant (f a) x +_) (sum-constant f ys x) ∙ c-add _ _ x

  coupling : ∀ {n r} (v : Q.N r) as (x : Cell n (suc (suc r)))
    → Q.c-step (λ ts → C.constant (v ts)) as x ≡ C.constant (Q.n-step v as) x
  coupling v as (skip x) = coupling v as x
  coupling {n = suc n} {r} v as (more x) = cong (λ u → u .fst x) (funExt⁻ (IsGroupHom.pres1 (Q.coupling n r .snd)) as)
  coupling v (a Vec.∷ Vec.[]) (end x) = sym (c-zero x)
  coupling v (a Vec.∷ b Vec.∷ as) (end x) = cong₂ _+_
    (cong (λ h → Q.sum h (combine a b)) (funExt (λ z → erase-constant (v (z Vec.∷ as)) x))
      ∙ sum-constant (λ z → v (z Vec.∷ as)) (combine a b) x)
    (coupling (λ ts → v (a Vec.∷ ts)) (b Vec.∷ as) x) ∙ c-add _ _ x

  private
    chain : ∀ j n (u : Q.W m j) (v : Q.N j) → (∀ ts x → u ts x ≡ C.constant (v ts) x)
      → ∀ z → dC j n u (include j n z) ≡ include j n (dN j n v z)
    chain j zero u v incoming tt = refl
    chain j (suc n) u v incoming (a , as) = ΣPathP
      (funExt (λ t → funExt (λ x → cong (u t x +_) (C.cocycle-constant (a t) x) ∙ +IdR _ ∙ incoming t x))
      , chain (suc j) n (Q.c-step (λ ts → C.constant (a ts))) (Q.n-step a) (coupling a) as)

  chain-map : ∀ v → dC zero m (λ _ _ → 0g) (include zero m v) ≡ include zero m (dN zero m (λ _ → 0g) v)
  chain-map = chain zero m (λ _ _ → 0g) (λ _ → 0g) (λ _ x → sym (c-zero x))

  reflect : ∀ j n → Cone.Window m j n → (v w : Normal j n) → include j n v ≡ include j n w → v ≡ w
  reflect j zero active tt tt eq = refl
  reflect j (suc n) (p , ps) (v , vs) (w , ws) eq = ΣPathP
    (funExt (λ t → sym (C.constant-canonical p (v t)) ∙ cong (λ u → u .fst t (canonical p)) eq ∙ C.constant-canonical p (w t))
    , reflect (suc j) n ps vs ws (cong snd eq))
