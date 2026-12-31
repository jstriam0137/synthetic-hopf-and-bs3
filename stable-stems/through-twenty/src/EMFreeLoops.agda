{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMFreeLoops where

-- Looping an additive operation at an arbitrary point has the same
-- value, in EM coordinates, as looping it at zero. No coherence of
-- the chosen additivity and unit proofs is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; cong-∙; cong₂Funct)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; EM→ΩEM+1; ΩEM+1→EM-gen; ΩEM+1→EM→ΩEM+1-gen; EM→ΩEM+1→EM-gen; ΩEM+1→EM-gen-hom;
   ΩEM+1-gen→EM-0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; assocₖ; commₖ)

module At (G : AbGroup ℓ-zero) (n : ℕ) where
  A = EM G n
  B = EM G (suc n)

  val : {x : B} → x ≡ x → A
  val {x} = ΩEM+1→EM-gen n x

  image : {X : Type} (f : X → B) {x : X} → x ≡ x → A
  image f p = val (cong f p)

  abstract
    invariant : {x y : B} (p : x ≡ x) (q : x ≡ y) → val p ≡ val (sym q ∙∙ p ∙∙ q)
    invariant p q i = val (doubleCompPath-filler (sym q) p q i)

    at-zero : (x : B) (a : A) → image (x +ₖ_) (EM→ΩEM+1 n a) ≡ a
    at-zero x a = invariant _ (rUnitₖ (suc n) x) ∙ EM→ΩEM+1→EM-gen n x a

  module From (H : AbGroup ℓ-zero) (m : ℕ) where
    C = EM H (suc m)
    abstract
      move : (f : C → B) {x : C} (p : x ≡ x) →
        image f p ≡ image (λ z → f (x +ₖ z)) (EM→ΩEM+1 m (ΩEM+1→EM-gen m x p))
      move f {x} p = cong (image f) (sym (ΩEM+1→EM→ΩEM+1-gen m x p))
        ∙ cong val (cong-∙∙ f (sym r) (cong (x +ₖ_) a) r)
        ∙ sym (invariant (cong (λ z → f (x +ₖ z)) a) (cong f r))
        where
        r : x +ₖ 0ₖ (suc m) ≡ x
        r = rUnitₖ (suc m) x
        a : Path (EM H (suc m)) (0ₖ (suc m)) (0ₖ (suc m))
        a = EM→ΩEM+1 m (ΩEM+1→EM-gen m x p)

  abstract
    translate : (x : B) {y : B} (q : y ≡ y) → image (x +ₖ_) q ≡ val q
    translate x {y} q = From.move G n (x +ₖ_) q
      ∙ cong (λ f → image f (EM→ΩEM+1 n (val q))) (funExt (assocₖ (suc n) x y))
      ∙ at-zero (x +ₖ y) (val q)

    plus : {x y : B} (p : x ≡ x) (q : y ≡ y) → val (cong₂ _+ₖ_ p q) ≡ val p +ₖ val q
    plus {x} {y} p q = cong val (cong₂Funct _+ₖ_ p q)
      ∙ ΩEM+1→EM-gen-hom n (x +ₖ y) (cong (_+ₖ y) p) (cong (x +ₖ_) q)
      ∙ cong₂ _+ₖ_ (cong (λ f → image f p) (funExt λ z → commₖ (suc n) z y)
          ∙ translate y p) (translate x q)

  module Map (H : AbGroup ℓ-zero) (m : ℕ) (f : EM∙ H (suc m) →∙ EM∙ G (suc n))
          (additive : (x y : EM H (suc m)) → fst f (x +ₖ y) ≡ fst f x +ₖ fst f y) where
    loop : EM H m → A
    loop a = ΩEM+1→EM n (fst (Ω→ f) (EM→ΩEM+1 m a))

    abstract
      formula : {x : EM H (suc m)} (p : x ≡ x) →
        image (fst f) p ≡ loop (ΩEM+1→EM-gen m x p)
      formula {x} p = From.move H m (fst f) p
        ∙ cong (λ g → image g a) (funExt (additive x))
        ∙ translate (fst f x) (cong (fst f) a)
        ∙ invariant (cong (fst f) a) (snd f)
        ∙ ΩEM+1-gen→EM-0ₖ n (fst (Ω→ f) a)
        where
        a : Path (EM H (suc m)) (0ₖ (suc m)) (0ₖ (suc m))
        a = EM→ΩEM+1 m (ΩEM+1→EM-gen m x p)

      compare : {x y : EM H (suc m)} (p q : x ≡ y) →
        val (sym (cong (fst f) p) ∙ cong (fst f) q) ≡ loop (ΩEM+1→EM-gen m y (sym p ∙ q))
      compare p q = cong val (sym (cong-∙ (fst f) (sym p) q)) ∙ formula (sym p ∙ q)
