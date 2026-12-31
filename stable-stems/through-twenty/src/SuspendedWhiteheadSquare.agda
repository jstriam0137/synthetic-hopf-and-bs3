{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedWhiteheadSquare where

-- Naturality of nullity of the Whitehead square. A map which
-- annihilates the source square takes its two meridians to commuting
-- loops. Hence the target square vanishes on the suspended smash.
-- The two smash coordinates may be taken in either order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
open import Cubical.HITs.Susp using (suspFun∙; toSuspPointed; suspFunIdFun)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘; Ω→const)
open import SuspensionSmash using (loop-map)
import ReducedCupFactors
import WhiteheadCommutes
import WhiteheadOnSuspension

module At {m n : ℕ} (q : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  s = suc m
  r = suc n
  module A = WhiteheadCommutes.At m
  module B = WhiteheadCommutes.At n
  private module R = ReducedCupFactors.For (ptSn (suc r))

  f = suspFun∙ (fst q)
  Null = f ∘∙ A.W ≡ const∙ (S₊∙ (suc (s + s))) B.Y

  private
    abstract
      trivial : Null → (z : S₊ (s + s)) → cong (fst f) (fst A.w z) ≡ refl
      trivial h z = let p = fst (toSuspPointed (S₊∙ (s + s))) z in
        rUnit _ ∙ sym (Ω→∘ f A.W p) ∙ cong (λ g → fst (Ω→ g) p) h
          ∙ cong (λ g → fst g p) Ω→const

  abstract
    commute : Null → (x y : S₊ s) →
      B.σ (fst q x) ∙ B.σ (fst q y) ≡ B.σ (fst q y) ∙ B.σ (fst q x)
    commute h x y = sym (cong₂ _∙_ (loop-map q x) (loop-map q y))
      ∙ A.Pair.read-after x y (fst f) (trivial h (x ⌣S y))
      ∙ cong₂ _∙_ (loop-map q y) (loop-map q x)

    reversed : Null → (w : S₊∙ (s + s) →∙ S₊∙ (r + r)) →
      ((x y : S₊ s) → fst w (x ⌣S y) ≡ fst q y ⌣S fst q x) →
      WhiteheadOnSuspension.At.Empty B.W w
    reversed h w eval = WhiteheadOnSuspension.At.write B.W w
      (R.ext s s {f = λ z → fst B.w (fst w z)} {g = λ _ → refl} λ x y →
        cong (fst B.w) (eval x y) ∙ B.Pair.write (fst q y) (fst q x) (commute h y x))

    -- Conversely, commutation on these coordinates suffices. The
    -- homotopy on the product detects nullity on the whole smash.
    reflect : (w : S₊∙ (s + s) →∙ S₊∙ (r + r)) →
      ((x y : S₊ s) → fst w (x ⌣S y) ≡ fst q x ⌣S fst q y) →
      WhiteheadOnSuspension.At.Empty B.W w → Null
    reflect w eval h = constantPointed≡ (f ∘∙ A.W) ((λ i x → fst f (fst A.W (suspFunIdFun (~ i) x)))
      ∙ cong fst (U.write (R.ext s s {f = fst U.w} {g = λ _ → refl} λ x y →
        Ω→∘ f A.W (fst (toSuspPointed (S₊∙ (s + s))) (x ⌣S y)) ∙ sym (rUnit _)
        ∙ A.Pair.write-after x y (fst f)
            (cong₂ _∙_ (loop-map q x) (loop-map q y)
            ∙ B.Pair.read (fst q x) (fst q y)
                (cong (fst B.w) (sym (eval x y)) ∙ WhiteheadOnSuspension.At.read B.W w h (x ⌣S y))
            ∙ sym (cong₂ _∙_ (loop-map q y) (loop-map q x))))))
      where
      module U = WhiteheadOnSuspension.At (f ∘∙ A.W) (idfun∙ (S₊∙ (s + s)))

    direct : Null → (w : S₊∙ (s + s) →∙ S₊∙ (r + r)) →
      ((x y : S₊ s) → fst w (x ⌣S y) ≡ fst q x ⌣S fst q y) →
      WhiteheadOnSuspension.At.Empty B.W w
    direct h w eval = WhiteheadOnSuspension.At.write B.W w
      (R.ext s s {f = λ z → fst B.w (fst w z)} {g = λ _ → refl} λ x y →
        cong (fst B.w) (eval x y) ∙ B.Pair.write (fst q x) (fst q y) (commute h x y))
