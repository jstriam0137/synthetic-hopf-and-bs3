{-# OPTIONS --safe --cubical --guardedness #-}
module MixedSignedDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; _+_)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)

two-power : ℕ → ℤ
two-power zero = pos 1
two-power (suc n) = two-power n + two-power n

module At {ℓ} (G : Group ℓ) where
  private module T = GroupStr (snd G)
  Signed : fst G → fst G → Type ℓ
  Signed a b = (a ≡ b) ⊎ (a ≡ T.inv b)

  reverse : {a b : fst G} → Signed a b → Signed b a
  reverse (inl p) = inl (sym p)
  reverse {b = b} (inr p) = inr (sym (cong T.inv p ∙ GroupTheory.invInv G b))

  chain : {a b c : fst G} → Signed a b → Signed b c → Signed a c
  chain (inl p) (inl q) = inl (p ∙ q)
  chain (inl p) (inr q) = inr (p ∙ q)
  chain (inr p) (inl q) = inr (p ∙ cong T.inv q)
  chain {c = c} (inr p) (inr q) = inl (p ∙ cong T.inv q ∙ GroupTheory.invInv G c)

  image : ∀ {ℓ'} {H : Group ℓ'} (f : GroupHom H G) {a b} →
    (a ≡ b) ⊎ (a ≡ GroupStr.inv (snd H) b) → Signed (fst f a) (fst f b)
  image f (inl p) = inl (cong (fst f) p)
  image f (inr p) = inr (cong (fst f) p ∙ IsGroupHom.presinv (snd f) _)

  doubles : ℕ → fst G → fst G
  doubles zero a = a
  doubles (suc n) a = doubles n a T.· doubles n a

  compare : (n : ℕ) {a b : fst G} → Signed a b →
    Signed (doubles n a) ((two-power n) ℤ[ G ]· b)
  compare zero {b = b} p = chain p (inl (sym (T.·IdR b)))
  compare (suc n) {a} {b} p with compare n p
  ... | inl q = inl (cong₂ T._·_ q q ∙ sym (distrℤ· G b (two-power n) (two-power n)))
  ... | inr q = inr (cong₂ T._·_ q q ∙ sym (GroupTheory.invDistr G _ _)
    ∙ cong T.inv (sym (distrℤ· G b (two-power n) (two-power n))))
