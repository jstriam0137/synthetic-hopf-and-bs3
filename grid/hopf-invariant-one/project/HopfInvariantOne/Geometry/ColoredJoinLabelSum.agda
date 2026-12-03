{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinLabelSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (Label; old; vertex; extend)

private
  Code : {m s : ℕ} → Label m s → Label m s → Type₀
  Code (old u) (old v) = u ≡ v
  Code (old u) vertex = ⊥
  Code (old u) (extend v) = ⊥
  Code vertex (old v) = ⊥
  Code vertex vertex = Unit
  Code (extend u) (old v) = ⊥
  Code (extend u) (extend v) = u ≡ v
  reflexive : {m s : ℕ} (u : Label m s) → Code u u
  reflexive (old u) = refl
  reflexive vertex = tt
  reflexive (extend u) = refl
  decode : {m s : ℕ} {u v : Label m s} → u ≡ v → Code u v
  decode {u = u} p = subst (Code u) p (reflexive u)

sum : (m s : ℕ) (G : AbGroup ℓ-zero) → (Label m s → G .fst) → G .fst
sum zero s G f = AbGroupStr.0g (G .snd)
sum (suc m) zero G f = AbGroupStr._+_ (G .snd) (sum m zero G (λ u → f (old u))) (f vertex)
sum (suc m) (suc s) G f = AbGroupStr._+_ (G .snd)
  (sum m (suc s) G (λ u → f (old u))) (sum m s G (λ u → f (extend u)))

module At (G : AbGroup ℓ-zero) where
  open AbGroupStr (G .snd)
  zero-sum : ∀ m s (f : Label m s → G .fst) → ((u : Label m s) → f u ≡ 0g) → sum m s G f ≡ 0g
  zero-sum zero s f z = refl
  zero-sum (suc m) zero f z = cong₂ _+_ (zero-sum m zero _ (λ u → z (old u))) (z vertex) ∙ +IdL 0g
  zero-sum (suc m) (suc s) f z = cong₂ _+_ (zero-sum m (suc s) _ (λ u → z (old u)))
    (zero-sum m s _ (λ u → z (extend u))) ∙ +IdL 0g

  single : ∀ {m s} (v : Label m s) (f : Label m s → G .fst)
    → ((u : Label m s) → (u ≡ v → ⊥) → f u ≡ 0g) → sum m s G f ≡ f v
  single {s = zero} (old {m} v) f off =
    cong₂ _+_ (single v (λ u → f (old u)) (λ u neq → off (old u) (λ p → neq (decode {u = old u} {v = old v} p))))
      (off vertex (decode {u = vertex} {v = old v})) ∙ +IdR _
  single {s = suc s} (old {m} v) f off =
    cong₂ _+_ (single v (λ u → f (old u)) (λ u neq → off (old u) (λ p → neq (decode {u = old u} {v = old v} p))))
      (zero-sum m s _ (λ w → off (extend w) (decode {u = extend w} {v = old v}))) ∙ +IdR _
  single (vertex {m}) f off = cong (_+ f vertex)
    (zero-sum m zero _ (λ w → off (old w) (decode {u = old w} {v = vertex}))) ∙ +IdL _
  single {s = suc s} (extend {m} v) f off =
    cong₂ _+_ (zero-sum m (suc s) _ (λ w → off (old w) (decode {u = old w} {v = extend v})))
      (single v (λ u → f (extend u)) (λ u neq → off (extend u) (λ p → neq (decode {u = extend u} {v = extend v} p)))) ∙ +IdL _

map-sum : {A B : AbGroup ℓ-zero} (h : AbGroupHom A B) (m s : ℕ) (f : Label m s → A .fst) →
  h .fst (sum m s A f) ≡ sum m s B (λ u → h .fst (f u))
map-sum h zero s f = IsGroupHom.pres1 (h .snd)
map-sum {B = B} h (suc m) zero f = IsGroupHom.pres· (h .snd) _ _
  ∙ cong (λ x → AbGroupStr._+_ (B .snd) x (h .fst (f vertex))) (map-sum h m zero (λ u → f (old u)))
map-sum {B = B} h (suc m) (suc s) f = IsGroupHom.pres· (h .snd) _ _
  ∙ cong₂ (AbGroupStr._+_ (B .snd)) (map-sum h m (suc s) (λ u → f (old u))) (map-sum h m s (λ u → f (extend u)))

module Reconstruct (m s : ℕ) (A : AbGroup ℓ-zero) (H : Label m s → AbGroup ℓ-zero)
  (coordinates : AbGroupEquiv A (ΠAbGroup H)) where
  private
    read : (v : Label m s) → AbGroupHom A (H v)
    read v .fst x = coordinates .fst .fst x v
    IsGroupHom.pres· (read v .snd) x y = funExt⁻ (IsGroupHom.pres· (coordinates .snd) x y) v
    IsGroupHom.pres1 (read v .snd) = funExt⁻ (IsGroupHom.pres1 (coordinates .snd)) v
    IsGroupHom.presinv (read v .snd) x = funExt⁻ (IsGroupHom.presinv (coordinates .snd) x) v
  assemble : (x : A .fst) (cells : Label m s → A .fst)
    → ((v : Label m s) → read v .fst (cells v) ≡ read v .fst x)
    → ((u v : Label m s) → (u ≡ v → ⊥) → read v .fst (cells u) ≡ AbGroupStr.0g (H v .snd))
    → sum m s A cells ≡ x
  assemble x cells diag off = isoFunInjective (equivToIso (coordinates .fst)) (sum m s A cells) x
    (funExt λ v → map-sum (read v) m s cells ∙ At.single (H v) v (λ u → read v .fst (cells u)) (λ u neq → off u v neq) ∙ diag v)
