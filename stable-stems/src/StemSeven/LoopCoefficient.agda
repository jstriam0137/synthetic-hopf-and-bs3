{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LoopCoefficient where

-- A degree-six coefficient map into three loops of the actual
-- mod-three degree-nine model. Its composite with tripling is null.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel; rUnit; lUnit)
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties

triple : {n : ℕ} → coHomK n → coHomK n
triple x = x +ₖ (x +ₖ x)

null-loop : {A B : Type₀} (f : A → B) (b : B) → ((x : A) → f x ≡ b) →
  (a : A) (p : a ≡ a) → cong f p ≡ refl
null-loop f b h a p = rUnit (cong f p) ∙ cong (cong f p ∙_)
  (sym (Cubical.Foundations.GroupoidLaws.rCancel (h a)))
  ∙ Cubical.Foundations.GroupoidLaws.assoc _ _ _
  ∙ cong (_∙ sym (h a)) (Square→compPath {p = cong f p} {q = refl} {r = h a} {s = h a}
    (λ i → h (p i)) ∙ sym (rUnit (h a))) ∙ Cubical.Foundations.GroupoidLaws.rCancel _

module Down (n : ℕ) (T : Pointed₀) (f : coHomK-ptd (suc (suc n)) →∙ T)
  (nil : (x : coHomK (suc (suc n))) → fst f (triple x) ≡ pt T) where
  k = suc n
  j = Kn→ΩKn+1 k
  g = fst (Ω→ f)
  opaque
    op : coHomK-ptd k →∙ Ω T
    op = (λ x → g (j x)) , cong g (Kn→ΩKn+10ₖ k) ∙ snd (Ω→ f)
    loop : (x : coHomK k) → fst op x ≡ g (j x)
    loop x = refl

    add : (x y : coHomK k) → fst op (x +ₖ y) ≡ fst op x ∙ fst op y
    add x y = cong g (Kn→ΩKn+1-hom k x y) ∙ Ω→pres∙ f (j x) (j y)

    three : (x : coHomK k) → fst op (triple x) ≡ refl
    three x = cong g (Kn→ΩKn+1-hom k x (x +ₖ x) ∙ cong (j x ∙_) (Kn→ΩKn+1-hom k x x)
      ∙ ∙≡+₂ n (j x) (j x ∙ j x) ∙ cong (cong₂ _+ₖ_ (j x)) (∙≡+₂ n (j x) (j x)))
      ∙ cong (λ p → sym (snd f) ∙∙ p ∙∙ snd f)
        (null-loop (λ z → fst f (triple z)) (pt T) nil (0ₖ (suc k)) (j x))
      ∙ ∙∙lCancel (snd f)

